import Canon.Other.Proofs.FiniteType.CasimirTensor
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.SerreLift
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Invariant forms on the Lie algebra of a Cartan matrix

If the columns of the Cartan matrix are linearly independent, an invariant symmetric form that
vanishes on each pair of opposite generators is zero. A symmetric form has at most one Casimir
tensor.
-/

noncomputable section

namespace Canon

open scoped TensorProduct

namespace FiniteType

variable {k : Type*} [CommRing k] {g : Type*} [AddCommGroup g] [Module k g]
  {B : g →ₗ[k] g →ₗ[k] k} {t t' : g ⊗[k] g}

/-- A symmetric form has at most one Casimir tensor. -/
theorem IsCasimirTensor.unique (hs : ∀ x y, B x y = B y x) (h : IsCasimirTensor B t)
    (h' : IsCasimirTensor B t') : t = t' := by
  let L (u : g ⊗[k] g) (y : g) : g := TensorProduct.lid k g (LinearMap.rTensor g (B.flip y) u)
  have hL : ∀ u y z, B (L u y) z =
      B (TensorProduct.rid k g (LinearMap.lTensor g (B.flip z) u)) y := fun u y z => by
    induction u with
    | zero => simp [L]
    | tmul a c => simp [L, mul_comm]
    | add a c ha hc => simp [L] at ha hc ⊢; rw [ha, hc]
  have hrad : ∀ w, (∀ z, B w z = 0) → w = 0 := fun w hw => by
    have h0 : B.flip w = 0 := LinearMap.ext fun z => by simp [hs z w, hw z]
    simpa [h0] using (h w).symm
  have hid : ∀ y, L t' y = y := fun y => sub_eq_zero.1 <| hrad _ fun z => by
    rw [map_sub, LinearMap.sub_apply, hL, h', hs z y, sub_self]
  let L' (u : g ⊗[k] g) : g →ₗ[k] g :=
    { toFun := L u
      map_add' := fun x y => by
        induction u with
        | zero => simp [L]
        | tmul a c => simp [L]
        | add a c ha hc => simp [L] at ha hc ⊢
      map_smul' := fun r y => by
        induction u with
        | zero => simp [L]
        | tmul a c => simp [L, smul_smul]
        | add a c ha hc => simp [L] at ha hc ⊢ }
  have key : ∀ u, LinearMap.lTensor g (L' u) t = u := fun u => by
    induction u with
    | zero =>
      rw [show L' 0 = 0 from LinearMap.ext fun y => by simp [L', L], LinearMap.lTensor_zero]
      rfl
    | tmul a c =>
      have e : ∀ v, LinearMap.lTensor g (L' (a ⊗ₜ c)) v =
          TensorProduct.rid k g (LinearMap.lTensor g (B.flip a) v) ⊗ₜ c := fun v => by
        induction v with
        | zero => simp
        | tmul x y => simp [L', L, TensorProduct.smul_tmul, hs a y]
        | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
      rw [e, h a]
    | add a c ha hc =>
      rw [show L' (a + c) = L' a + L' c from LinearMap.ext fun y => by simp [L', L],
        LinearMap.lTensor_add, LinearMap.add_apply, ha, hc]
  rw [← key t', show L' t' = LinearMap.id from LinearMap.ext hid, LinearMap.lTensor_id]
  rfl

end FiniteType

namespace SerreLift

open CartanMatrix

variable {I : Type*} [DecidableEq I] {A : Matrix I I ℤ}

/-- The generator `e i`, or for `false` the generator `f i`. -/
def root (A : Matrix I I ℤ) (σ : Bool) (i : I) : Matrix.ToLieAlgebra ℂ A :=
  gen A (cond σ (.E i) (.F i))

/-- The sign of a side. -/
def side (σ : Bool) : ℤ := cond σ 1 (-1)

theorem lie_H_root (k : I) (σ : Bool) (j : I) :
    ⁅gen A (.H k), root A σ j⁆ = (side σ * A k j) • root A σ j := by
  cases σ <;> simp [root, side, lie_H_E, lie_H_F]

theorem lie_H_H (i j : I) : ⁅gen A (.H i), gen A (.H j)⁆ = 0 := by
  have h := mk_eq_zero (A := A) (x := Relations.HH ℂ (i, j))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))))
  change mkHom A ⁅FreeLieAlgebra.of ℂ (Generators.H i), FreeLieAlgebra.of ℂ (Generators.H j)⁆ = 0
    at h
  rwa [LieHom.map_lie, mkHom_of, mkHom_of] at h

theorem lie_E_F_ne {i j : I} (hij : i ≠ j) : ⁅gen A (.E i), gen A (.F j)⁆ = 0 := by
  have h := mk_eq_zero (A := A) (x := Relations.EF ℂ (i, j))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))))
  rw [show Relations.EF ℂ (i, j) =
    ⁅FreeLieAlgebra.of ℂ (Generators.E i), FreeLieAlgebra.of ℂ (Generators.F j)⁆ from
      if_neg hij] at h
  change mkHom A _ = 0 at h
  rwa [LieHom.map_lie, mkHom_of, mkHom_of] at h

theorem lie_root_not (σ : Bool) (a b : I) :
    ⁅root A σ a, root A (!σ) b⁆ = if a = b then side σ • gen A (.H a) else 0 := by
  split_ifs with hab
  · subst hab
    cases σ
    · simpa [root, side] using (lie_skew _ _).symm.trans (congrArg (- ·) (lie_E_F (A := A) a))
    · simpa [root, side] using lie_E_F (A := A) a
  · cases σ
    · simpa [root] using (lie_skew _ _).symm.trans
        (congrArg (- ·) (lie_E_F_ne (A := A) (Ne.symm hab)))
    · simpa [root] using lie_E_F_ne (A := A) hab

/-- The iterated bracket of the generators of one side along a list. -/
def word (A : Matrix I I ℤ) (σ : Bool) (l : List I) (i : I) : Matrix.ToLieAlgebra ℂ A :=
  l.foldr (fun a x => ⁅root A σ a, x⁆) (root A σ i)

/-- The multiplicities of the letters of a non-empty word. -/
def multidegree (l : List I) (i : I) : I →₀ ℤ :=
  l.foldr (fun a m => Finsupp.single a 1 + m) (Finsupp.single i 1)

theorem multidegree_ne_zero (l : List I) (i : I) : multidegree l i ≠ 0 := by
  have h : 1 ≤ multidegree l i i := by
    induction l with
    | nil => simp [multidegree]
    | cons a l ih =>
      have h' : (0 : ℤ) ≤ Finsupp.single a (1 : ℤ) i := by
        rw [Finsupp.single_apply]; split_ifs <;> simp
      rw [multidegree, List.foldr_cons, Finsupp.add_apply, ← multidegree]
      omega
  intro h0
  rw [h0] at h
  simp at h

theorem lie_H_word (k : I) (σ : Bool) (l : List I) (i : I) :
    ⁅gen A (.H k), word A σ l i⁆ =
      (side σ * Finsupp.linearCombination ℤ (A k) (multidegree l i)) • word A σ l i := by
  induction l with
  | nil => simp [word, multidegree, lie_H_root]
  | cons a l ih =>
    simp only [word, multidegree, List.foldr_cons] at ih ⊢
    rw [leibniz_lie, lie_H_root, ih, zsmul_lie, lie_zsmul, ← add_smul, map_add,
      Finsupp.linearCombination_single, one_smul, mul_add]

/-- The span of the words of one side. -/
def wordSpan (A : Matrix I I ℤ) (σ : Bool) : Submodule ℂ (Matrix.ToLieAlgebra ℂ A) :=
  Submodule.span ℂ (Set.range fun p : List I × I => word A σ p.1 p.2)

/-- The span of the coroots. -/
def corootSpan (A : Matrix I I ℤ) : Submodule ℂ (Matrix.ToLieAlgebra ℂ A) :=
  Submodule.span ℂ (Set.range fun k => gen A (.H k))

theorem word_mem (σ : Bool) (l : List I) (i : I) : word A σ l i ∈ wordSpan A σ :=
  Submodule.subset_span ⟨(l, i), rfl⟩

theorem H_mem (k : I) : gen A (.H k) ∈ corootSpan A :=
  Submodule.subset_span ⟨k, rfl⟩

theorem lie_mem_of_span {S : Set (Matrix.ToLieAlgebra ℂ A)} {x : Matrix.ToLieAlgebra ℂ A}
    {T : Submodule ℂ (Matrix.ToLieAlgebra ℂ A)} (h : ∀ v ∈ S, ⁅x, v⁆ ∈ T) :
    ∀ v ∈ Submodule.span ℂ S, ⁅x, v⁆ ∈ T := fun v hv => by
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => simp
  | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
  | smul r v _ hv => rw [lie_smul]; exact T.smul_mem r hv

theorem root_lie_corootSpan (σ : Bool) (a : I) :
    ∀ v ∈ corootSpan A, ⁅root A σ a, v⁆ ∈ wordSpan A σ :=
  lie_mem_of_span fun v ⟨k, hk⟩ => by
    rw [← hk, ← lie_skew, lie_H_root]
    exact neg_mem (zsmul_mem (word_mem σ [] a) _)

theorem root_lie_wordSpan (σ : Bool) (a : I) :
    ∀ v ∈ wordSpan A σ, ⁅root A σ a, v⁆ ∈ wordSpan A σ :=
  lie_mem_of_span fun _ ⟨⟨l, i⟩, hv⟩ => hv ▸ word_mem σ (a :: l) i

theorem root_lie_word_not (σ : Bool) (a : I) (l : List I) (i : I) :
    ⁅root A σ a, word A (!σ) l i⁆ ∈ wordSpan A (!σ) ⊔ corootSpan A := by
  induction l with
  | nil =>
    rw [word, List.foldr_nil, lie_root_not]
    split_ifs
    · exact Submodule.mem_sup_right (zsmul_mem (H_mem _) _)
    · exact zero_mem _
  | cons b l ih =>
    rw [word, List.foldr_cons, ← word, leibniz_lie, lie_root_not]
    refine add_mem ?_ ?_
    · split_ifs
      · rw [zsmul_lie, lie_H_word]
        exact Submodule.mem_sup_left (zsmul_mem (zsmul_mem (word_mem _ _ _) _) _)
      · simp
    · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 ih
      rw [← huv, lie_add]
      exact Submodule.mem_sup_left
        (add_mem (root_lie_wordSpan _ b u hu) (root_lie_corootSpan _ b v hv))

/-- The words of both sides and the coroots span the Lie algebra. -/
theorem mem_wordSpan_sup (y : Matrix.ToLieAlgebra ℂ A) :
    y ∈ wordSpan A true ⊔ wordSpan A false ⊔ corootSpan A := by
  let V := wordSpan A true ⊔ wordSpan A false ⊔ corootSpan A
  have hw : ∀ σ, wordSpan A σ ≤ V := fun σ => by
    cases σ
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_left.trans le_sup_left
  have hc : corootSpan A ≤ V := le_sup_right
  have hroot : ∀ σ a, ∀ v ∈ V, ⁅root A σ a, v⁆ ∈ V := fun σ a v hv => by
    have h1 : ∀ τ, ∀ u ∈ wordSpan A τ, ⁅root A σ a, u⁆ ∈ V := fun τ u hu => by
      rcases Bool.eq_or_eq_not τ σ with rfl | rfl
      · exact hw _ (root_lie_wordSpan _ a u hu)
      · refine lie_mem_of_span ?_ u hu
        rintro _ ⟨⟨l, i⟩, rfl⟩
        exact sup_le (hw _) hc (root_lie_word_not σ a l i)
    obtain ⟨u, hu, w, hwm, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
    rw [lie_add, lie_add]
    exact add_mem (add_mem (h1 _ u₁ hu₁) (h1 _ u₂ hu₂)) (hw σ (root_lie_corootSpan σ a w hwm))
  have hH : ∀ k, ∀ v ∈ V, ⁅gen A (.H k), v⁆ ∈ V := fun k v hv => by
    have h1 : ∀ τ, ∀ u ∈ wordSpan A τ, ⁅gen A (.H k), u⁆ ∈ V := fun τ =>
      lie_mem_of_span fun w ⟨⟨l, i⟩, hp⟩ => hp ▸ by
        rw [lie_H_word]; exact hw τ (zsmul_mem (word_mem _ _ _) _)
    have h2 : ∀ u ∈ corootSpan A, ⁅gen A (.H k), u⁆ ∈ V :=
      lie_mem_of_span fun w ⟨j, hj⟩ => by rw [← hj, lie_H_H]; exact zero_mem _
    obtain ⟨u, hu, w, hwm, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
    rw [lie_add, lie_add]
    exact add_mem (add_mem (h1 _ u₁ hu₁) (h1 _ u₂ hu₂)) (h2 w hwm)
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ A) :=
    { carrier := {x | x ∈ V ∧ ∀ v ∈ V, ⁅x, v⁆ ∈ V}
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun v hv => by
        rw [add_lie]; exact add_mem (ha.2 v hv) (hb.2 v hv)⟩
      zero_mem' := ⟨zero_mem _, fun v _ => by simp⟩
      smul_mem' := fun c a ha => ⟨V.smul_mem c ha.1, fun v hv => by
        rw [smul_lie]; exact V.smul_mem c (ha.2 v hv)⟩
      lie_mem' := fun {a b} ha hb => ⟨ha.2 b hb.1, fun v hv => by
        rw [lie_lie]; exact sub_mem (ha.2 _ (hb.2 v hv)) (hb.2 _ (ha.2 v hv))⟩ }
  refine (eq_top_of_gen_mem S (fun g => ?_) y).1
  cases g with
  | H k => exact ⟨hc (H_mem k), hH k⟩
  | E i => exact ⟨hw true (word_mem true [] i), hroot true i⟩
  | F i => exact ⟨hw false (word_mem false [] i), hroot false i⟩

variable {D : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] ℂ}

/-- An invariant form that vanishes on opposite generators is zero, if the columns of `A` are
linearly independent and its diagonal has no zero. -/
theorem invariantForm_eq_zero
    (hA : ∀ m : I →₀ ℤ, (∀ k, Finsupp.linearCombination ℤ (A k) m = 0) → m = 0)
    (hdiag : ∀ i, A i i ≠ 0) (hi : ∀ x y z, D ⁅x, y⁆ z = D x ⁅y, z⁆)
    (h0 : ∀ i, D (gen A (.E i)) (gen A (.F i)) = 0) : D = 0 := by
  have hHv : ∀ k v, D (gen A (.H k)) v = 0 := fun k v => by
    have hv := mem_wordSpan_sup v
    have hc : ∀ l, D (gen A (.H k)) (gen A (.H l)) = 0 := fun l => by
      rw [← lie_E_F, hi, ← lie_skew, lie_H_F, neg_neg, map_zsmul, h0, smul_zero]
    have hword : ∀ σ l i, D (gen A (.H k)) (word A σ l i) = 0 := fun σ l i => by
      by_contra hne
      refine multidegree_ne_zero l i (hA _ fun m => ?_)
      have h := hi (gen A (.H k)) (gen A (.H m)) (word A σ l i)
      rw [lie_H_H, lie_H_word, map_zsmul, map_zero, LinearMap.zero_apply, zsmul_eq_mul] at h
      rcases mul_eq_zero.1 h.symm with h | h
      · rcases mul_eq_zero.1 (Int.cast_eq_zero.1 h) with h | h
        · cases σ <;> simp [side] at h
        · exact h
      · exact absurd h hne
    suffices h : wordSpan A true ⊔ wordSpan A false ⊔ corootSpan A ≤
        LinearMap.ker (D (gen A (.H k))) from LinearMap.mem_ker.1 (h hv)
    refine sup_le (sup_le ?_ ?_) ?_ <;> refine Submodule.span_le.2 ?_
    · rintro _ ⟨⟨l, i⟩, rfl⟩; exact hword _ l i
    · rintro _ ⟨⟨l, i⟩, rfl⟩; exact hword _ l i
    · rintro _ ⟨l, rfl⟩; exact hc l
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ A) :=
    { LinearMap.ker D with
      lie_mem' := fun {a b} ha _ => by
        change D ⁅a, b⁆ = 0
        ext z
        rw [hi, LinearMap.mem_ker.1 ha]
        rfl }
  refine LinearMap.ext fun x => LinearMap.mem_ker.1 (eq_top_of_gen_mem S (fun g => ?_) x)
  have hroot : ∀ σ i, D (root A σ i) = 0 := fun σ i => LinearMap.ext fun z => by
    have h := hi (gen A (.H i)) (root A σ i) z
    rw [hHv, lie_H_root, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul] at h
    refine (mul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 (mul_ne_zero ?_ (hdiag i)))
    cases σ <;> simp [side]
  cases g with
  | H k => exact LinearMap.ext (hHv k)
  | E i => exact hroot true i
  | F i => exact hroot false i

end SerreLift

end Canon
