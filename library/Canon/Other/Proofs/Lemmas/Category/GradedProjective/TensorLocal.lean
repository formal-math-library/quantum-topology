import Canon.Other.Proofs.Category.GradedProjective.Tensor
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Indecomposable
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Outer tensor products of absolutely local modules

Over a field, the endomorphisms of degree zero of `X ⊠ Y` come from pairs of endomorphisms of
opposite degrees of `X` and `Y`. When `X` and `Y` are absolutely local, the pairs whose first
term is radical span a nilpotent ideal: a long product of them has many segments of degree zero.
Hence `X ⊠ Y` is absolutely local.

## Main statements

* `Canon.GradedProjective.isAbsolutelyLocal_boxObj`: `X ⊠ Y` is absolutely local.
-/

noncomputable section

namespace Canon

open CategoryTheory TensorProduct

open scoped Classical

/-- In a finite dimensional algebra all of whose elements are units or nilpotent, products of as
many nilpotents as the dimension are zero. -/
lemma list_prod_eq_zero_of_isUnit_or_isNilpotent {k R : Type*} [Field k] [Ring R] [Algebra k R]
    [FiniteDimensional k R] (h : ∀ r : R, IsUnit r ∨ IsNilpotent r) {l : List R}
    (hl : ∀ x ∈ l, IsNilpotent x) (hlen : Module.finrank k R ≤ l.length) : l.prod = 0 := by
  suffices key : ∀ l : List R, (∀ x ∈ l, IsNilpotent x) → l.prod ≠ 0 →
      Module.finrank k (LinearMap.range (LinearMap.mulLeft k l.prod)) + l.length ≤
        Module.finrank k R by
    by_contra hne
    have h1 : 0 < Module.finrank k (LinearMap.range (LinearMap.mulLeft k l.prod)) :=
      Module.finrank_pos_iff_exists_ne_zero.2
        ⟨⟨l.prod, 1, mul_one _⟩, fun e => hne (congrArg Subtype.val e)⟩
    have := key l hl hne
    omega
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    rw [List.prod_nil, List.length_nil, Nat.add_zero]
    exact Submodule.finrank_le _
  | append_singleton l x ih =>
    intro hl hne
    rw [List.prod_append, List.prod_singleton] at hne ⊢
    have hp : l.prod ≠ 0 := fun e => hne (by rw [e, zero_mul])
    have hle : LinearMap.range (LinearMap.mulLeft k (l.prod * x)) <
        LinearMap.range (LinearMap.mulLeft k l.prod) := by
      refine lt_of_le_of_ne (fun _ ⟨y, hy⟩ => ⟨x * y, by simpa [mul_assoc] using hy⟩) fun e => ?_
      obtain ⟨y, hy⟩ := e.ge ⟨1, mul_one l.prod⟩
      simp only [LinearMap.mulLeft_apply, mul_assoc] at hy
      have hu : IsUnit (1 - x * y) := by
        refine ((h (x * y)).resolve_left fun hu => ?_).isUnit_one_sub
        obtain ⟨z, hz⟩ := hu.exists_right_inv
        obtain ⟨n, hn⟩ := hl x (by simp)
        have h' : ∀ m : ℕ, x ^ m * (y * z) ^ m = 1 := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc x, ← mul_assoc x y z, hz, one_mul, ih]
        have h0 := h' n
        rw [hn, zero_mul] at h0
        exact hp (by rw [← mul_one l.prod, ← h0, mul_zero])
      exact hp (hu.mul_left_eq_zero.1 (by rw [mul_sub, mul_one, hy, sub_self]))
    have := ih (fun z hz => hl z (by simp [hz])) hp
    have := Submodule.finrank_lt_finrank_of_lt hle
    simp
    omega

/-- In a family of subsets that multiply as the degrees add and vanish outside a finite window,
long products vanish when long products in degree zero do. -/
lemma exists_list_prod_eq_zero {R : Type*} [MonoidWithZero R] (Q : ℤ → Set R)
    (hmul : ∀ ⦃d e : ℤ⦄ ⦃x y : R⦄, x ∈ Q d → y ∈ Q e → x * y ∈ Q (d + e))
    (W : Finset ℤ) (hW : ∀ d ∉ W, ∀ x ∈ Q d, x = 0) (L : ℕ)
    (h0 : ∀ l : List R, (∀ x ∈ l, x ∈ Q 0) → L ≤ l.length → l.prod = 0) :
    ∃ M, ∀ l : List (ℤ × R), (∀ p ∈ l, p.2 ∈ Q p.1) → M ≤ l.length →
      (l.map Prod.snd).prod = 0 := by
  refine ⟨W.card * L + 1, fun l hl hlen => ?_⟩
  suffices key : (l.map Prod.snd).prod = 0 ∨
      ∃ n : ℤ → ℕ, ∑ v ∈ W, n v = l.length ∧ ∀ v, 1 ≤ n v → ∃ (a t : R) (cs : List R),
        (l.map Prod.snd).prod = a * cs.prod * t ∧ cs.length + 1 = n v ∧ ∀ x ∈ cs, x ∈ Q 0 by
    rcases key with h | ⟨n, hn, hd⟩
    · exact h
    obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt (s := W) (f := fun _ => L) (g := n)
      (by simp; omega)
    obtain ⟨a, t, cs, he, hcs, hQ⟩ := hd v (by omega)
    rw [he, h0 cs hQ (by omega), mul_zero, zero_mul]
  suffices key : (l.map Prod.snd).prod = 0 ∨
      ((l = [] ∨ (l.map Prod.snd).prod ∈ Q (l.map Prod.fst).sum) ∧
      ∃ n : ℤ → ℕ, ∑ v ∈ W, n v = l.length ∧ ∀ v, 1 ≤ n v → ∃ (a t : R) (cs : List R),
        (l.map Prod.snd).prod = a * cs.prod * t ∧ cs.length + 1 = n v ∧ (∀ x ∈ cs, x ∈ Q 0) ∧
          ((l.map Prod.fst).sum = v ∧ t = 1 ∨ t ∈ Q ((l.map Prod.fst).sum - v))) from
    key.imp_right fun ⟨_, n, hn, hd⟩ => ⟨n, hn, fun v hv => by
      obtain ⟨a, t, cs, h1, h2, h3, -⟩ := hd v hv
      exact ⟨a, t, cs, h1, h2, h3⟩⟩
  clear hlen
  induction l using List.reverseRecOn with
  | nil => exact .inr ⟨.inl rfl, 0, by simp, fun v hv => absurd hv (by simp)⟩
  | append_singleton l p ih =>
    obtain ⟨d, x⟩ := p
    have hx : x ∈ Q d := hl (d, x) (by simp)
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.sum_append, List.sum_singleton]
    rcases ih (fun p hp => hl p (by simp [hp])) with h | ⟨hpre, n, hn, hd⟩
    · exact .inl (by rw [h, zero_mul])
    set D := (l.map Prod.fst).sum
    set p := (l.map Prod.snd).prod
    have hpre' : p * x ∈ Q (D + d) := by
      rcases hpre with rfl | h
      · simpa [p, D] using hx
      · exact hmul h hx
    by_cases hDW : D + d ∈ W
    swap
    · exact .inl (hW _ hDW _ hpre')
    refine .inr ⟨.inr hpre', Function.update n (D + d) (n (D + d) + 1), ?_, fun v hv => ?_⟩
    · rw [Finset.sum_update_of_mem hDW, List.length_append, List.length_singleton, ← hn,
        ← Finset.add_sum_erase W n hDW, Finset.sdiff_singleton_eq_erase]
      omega
    rcases Nat.eq_zero_or_pos (n v) with hv0 | hv0
    · obtain rfl : v = D + d := by
        by_contra hne
        rw [Function.update_of_ne hne, hv0] at hv
        omega
      exact ⟨p * x, 1, [], by simp, by simp [hv0], by simp, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨a, t, cs, he, hcs, hQ, ht⟩ := hd v hv0
    have ht' : t * x ∈ Q (D + d - v) := by
      rcases ht with ⟨rfl, rfl⟩ | ht
      · simpa using hx
      · have := hmul ht hx
        rwa [show D - v + d = D + d - v by ring] at this
    rcases eq_or_ne v (D + d) with rfl | hne
    · refine ⟨a, 1, cs ++ [t * x], ?_, by simp [hcs], ?_, .inl ⟨rfl, rfl⟩⟩
      · rw [he, List.prod_append, List.prod_singleton, mul_one, mul_assoc a, mul_assoc a,
          mul_assoc cs.prod]
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact hQ y hy
        · rw [List.mem_singleton.1 hy]
          simpa using ht'
    · exact ⟨a, t * x, cs, by rw [he, mul_assoc], by rw [Function.update_of_ne hne, hcs], hQ,
        .inr ht'⟩

namespace GradedProjective

section commRing

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [SetLike.GradedMonoid 𝒜]
  [SetLike.GradedMonoid ℬ]

/-- The outer tensor product `X ⊠ Y`. -/
abbrev boxObj (X : GradedProjective 𝒜) (Y : GradedProjective ℬ) :
    GradedProjective (tensorPiece 𝒜 ℬ) :=
  pairObj (NonUnitalAlgHom.id k (A ⊗[k] B)) (fun _ _ _ _ ha hb => tmul_mem_tensorPiece ha hb) X Y

/-- The map of outer tensor products given by a pair of maps. -/
abbrev boxHom {X X' : GradedProjective 𝒜} {Y Y' : GradedProjective ℬ} (f : X ⟶ X') (g : Y ⟶ Y') :
    boxObj X Y ⟶ boxObj X' Y' :=
  pairMap (NonUnitalAlgHom.id k (A ⊗[k] B)) (fun _ _ _ _ ha hb => tmul_mem_tensorPiece ha hb) f g

/-- The maps of degree `d`, as matrices. -/
def homPiece (X X' : GradedProjective 𝒜) (d : ℤ) : Submodule k (Matrix X.index X'.index A) where
  carrier := {M | (∀ i j, M i j ∈ 𝒜 (X.deg i - X'.deg j + d)) ∧ X.idem * M = M ∧ M * X'.idem = M}
  add_mem' {M N} hM hN := ⟨fun i j => add_mem (hM.1 i j) (hN.1 i j),
    by rw [Matrix.mul_add, hM.2.1, hN.2.1], by rw [Matrix.add_mul, hM.2.2, hN.2.2]⟩
  zero_mem' := ⟨fun _ _ => zero_mem _, Matrix.mul_zero _, Matrix.zero_mul _⟩
  smul_mem' c M hM := ⟨fun i j => Submodule.smul_mem _ c (hM.1 i j),
    by rw [Matrix.mul_smul, hM.2.1], by rw [Matrix.smul_mul, hM.2.2]⟩

/-- The endomorphisms of degree `d`, as matrices. -/
abbrev endPiece (X : GradedProjective 𝒜) (d : ℤ) : Submodule k (Matrix X.index X.index A) :=
  homPiece X X d

lemma mul_mem_homPiece {X X' X'' : GradedProjective 𝒜} {d e : ℤ} {M : Matrix X.index X'.index A}
    {M' : Matrix X'.index X''.index A} (hM : M ∈ homPiece X X' d) (hM' : M' ∈ homPiece X' X'' e) :
    M * M' ∈ homPiece X X'' (d + e) := by
  refine ⟨fun i j => ?_, by rw [← Matrix.mul_assoc, hM.2.1], by rw [Matrix.mul_assoc, hM'.2.2]⟩
  refine Matrix.mul_apply (M := M) ▸ sum_mem fun l _ => ?_
  have h := SetLike.GradedMul.mul_mem (hM.1 i l) (hM'.1 l j)
  rwa [show X.deg i - X'.deg l + d + (X'.deg l - X''.deg j + e) = X.deg i - X''.deg j + (d + e) by
    ring] at h

/-- Maps of degree `n` between outer tensor products are combinations of pairs of maps whose
degrees add to `n`. -/
lemma mem_span_pairMatrix {X X' : GradedProjective 𝒜} {Y Y' : GradedProjective ℬ} {n : ℤ}
    {F : Matrix (X.index × Y.index) (X'.index × Y'.index) (A ⊗[k] B)}
    (hF : F ∈ homPiece (boxObj X Y) (boxObj X' Y') n) :
    (F : Matrix (X.index × Y.index) (X'.index × Y'.index) (A ⊗[k] B)) ∈ Submodule.span
      k {G | ∃ d, ∃ M ∈ homPiece X X' d, ∃ N ∈ homPiece Y Y' (n - d),
      pairMatrix (NonUnitalAlgHom.id k (A ⊗[k] B)) M N = G} := by
  set S := Submodule.span k {G | ∃ d, ∃ M ∈ homPiece X X' d, ∃ N ∈ homPiece Y Y' (n - d),
      pairMatrix (NonUnitalAlgHom.id k (A ⊗[k] B)) M N = G}
  set φ := NonUnitalAlgHom.id k (A ⊗[k] B)
  have he : F = pairMatrix φ X.idem Y.idem * F * pairMatrix φ X'.idem Y'.idem :=
    (by
      have h1 : pairMatrix φ X.idem Y.idem * F = F := hF.2.1
      have h2 : F * pairMatrix φ X'.idem Y'.idem = F := hF.2.2
      rw [h1, h2])
  rw [he]
  conv in F => rw [Matrix.matrix_eq_sum_single F]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_mem fun p _ => sum_mem fun q _ => ?_
  have hpq := hF.1 p q
  revert hpq
  generalize F p q = z
  intro hz
  let S' : Submodule k (A ⊗[k] B) :=
    { carrier :=
        {z | pairMatrix φ X.idem Y.idem * Matrix.single p q z * pairMatrix φ X'.idem Y'.idem ∈ S}
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, Matrix.single_add, Matrix.mul_add, Matrix.add_mul]
        exact add_mem ha hb
      zero_mem' := by
        rw [Set.mem_ofPred_eq, Matrix.single_zero, Matrix.mul_zero, Matrix.zero_mul]
        exact zero_mem _
      smul_mem' := fun c a ha => by
        rw [Set.mem_ofPred_eq, ← Matrix.smul_single, Matrix.mul_smul, Matrix.smul_mul]
        exact Submodule.smul_mem _ c ha }
  refine (tensorPiece_le (S := S') fun j a b ha hb => ?_) hz
  set d := j - (X.deg p.1 - X'.deg q.1) with hd
  have hM : X.idem * Matrix.single p.1 q.1 a * X'.idem ∈ homPiece X X' d := by
    refine ⟨fun i l => ?_, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.idem_mul_idem],
      by rw [Matrix.mul_assoc, X'.idem_mul_idem]⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single q.1]
    · rw [Matrix.mul_single_apply_same]
      have := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (X.idem_mem i p.1) ha)
        (X'.idem_mem q.1 l)
      convert this using 2
      simp only [d]
      ring
    · intro r _ hr
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hr, zero_mul]
    · simp
  have hN : Y.idem * Matrix.single p.2 q.2 b * Y'.idem ∈ homPiece Y Y' (n - d) := by
    refine ⟨fun i l => ?_, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Y.idem_mul_idem],
      by rw [Matrix.mul_assoc, Y'.idem_mul_idem]⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single q.2]
    · rw [Matrix.mul_single_apply_same]
      have := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (Y.idem_mem i p.2) hb)
        (Y'.idem_mem q.2 l)
      have hdeg : (boxObj X Y).deg p = X.deg p.1 + Y.deg p.2 := rfl
      have hdeg' : (boxObj X' Y').deg q = X'.deg q.1 + Y'.deg q.2 := rfl
      rw [hdeg, hdeg'] at this
      convert this using 2
      simp only [d]
      ring
    · intro r _ hr
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hr, zero_mul]
    · simp
  refine Submodule.subset_span ⟨d, _, hM, _, hN, ?_⟩
  rw [← pairMatrix_mul, ← pairMatrix_mul]
  congr 2
  refine Matrix.ext fun u w => ?_
  obtain ⟨u, u'⟩ := u
  obtain ⟨w, w'⟩ := w
  rw [pairMatrix_apply]
  by_cases hu : p = (u, u') ∧ q = (w, w')
  · obtain ⟨rfl, rfl⟩ := hu
    simp only [Matrix.single_apply_same]
    rfl
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ hu]
    by_cases h1 : p.1 = u ∧ q.1 = w
    · rw [Matrix.single_apply_of_ne (i := p.2) (j := q.2)]
      · simp
      · rintro ⟨h2, h3⟩
        exact hu ⟨Prod.ext h1.1 h2, Prod.ext h1.2 h3⟩
    · rw [Matrix.single_apply_of_ne (i := p.1) (j := q.1) _ _ _ h1]
      simp

variable {X : GradedProjective 𝒜} {Y : GradedProjective ℬ} {d e : ℤ}
  {M M' : Matrix X.index X.index A} {N N' : Matrix Y.index Y.index B}

lemma mul_mem_endPiece (hM : M ∈ endPiece X d) (hM' : M' ∈ endPiece X e) :
    M * M' ∈ endPiece X (d + e) :=
  mul_mem_homPiece hM hM'

lemma matrix_mem_endPiece (f : End X) : matrix f ∈ endPiece X 0 :=
  ⟨fun i j => by rw [add_zero]; exact matrix_mem f i j, idem_mul_matrix f, matrix_mul_idem f⟩

/-- The endomorphism with a given matrix. -/
def endMk (M : Matrix X.index X.index A) (hM : M ∈ endPiece X 0) : End X :=
  homMk M (fun i j => by simpa using hM.1 i j) hM.2.1 hM.2.2

lemma matrix_pow_succ (f : End X) (n : ℕ) : matrix (f ^ (n + 1)) = matrix f ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, End.mul_def, matrix_comp, ih, ← pow_succ']

lemma isNilpotent_matrix_iff (f : End X) : IsNilpotent (matrix f) ↔ IsNilpotent f := by
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n + 1, ?_⟩
  · refine hom_ext ?_
    rw [matrix_pow_succ, pow_succ, hn, zero_mul]
    rfl
  · rw [← matrix_pow_succ, pow_succ, hn, zero_mul]
    rfl

end commRing

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [SetLike.GradedMonoid 𝒜]
  [SetLike.GradedMonoid ℬ] {X : GradedProjective 𝒜} {Y : GradedProjective ℬ} {d e : ℤ}
  {M M' : Matrix X.index X.index A} {N N' : Matrix Y.index Y.index B}

/-- An endomorphism of degree `d` is radical when `d ≠ 0` or it is nilpotent. -/
def IsRadical (X : GradedProjective 𝒜) (d : ℤ) (M : Matrix X.index X.index A) : Prop :=
  M ∈ endPiece X d ∧ (d = 0 → IsNilpotent M)

section radical

variable (hfin : ∀ n, (𝒜 n).FG) (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥) (hX : IsAbsolutelyLocal X)

include hfin hbdd hX in
/-- An absolutely local module has no invertible endomorphisms of nonzero degree. -/
lemma eq_zero_of_mul_eq_idem (hM : M ∈ endPiece X d) (hM' : M' ∈ endPiece X (-d))
    (h : M * M' = X.idem) : d = 0 := by
  let s : X ⟶ (GradedProjective.shift (-d)).obj X :=
    homMk (X := X) (Y := (GradedProjective.shift (-d)).obj X) M
      (fun i j => by
        show M i j ∈ 𝒜 (X.deg i - (X.deg j + -d))
        rw [show X.deg i - (X.deg j + -d) = X.deg i - X.deg j + d by ring]
        exact hM.1 i j) hM.2.1 hM.2.2
  let r : (GradedProjective.shift (-d)).obj X ⟶ X :=
    homMk (X := (GradedProjective.shift (-d)).obj X) (Y := X) M'
      (fun i j => by
        show M' i j ∈ 𝒜 (X.deg i + -d - X.deg j)
        rw [show X.deg i + -d - X.deg j = X.deg i - X.deg j + -d by ring]
        exact hM'.1 i j) hM'.2.1 hM'.2.2
  have := (hX.shift (-d)).isLocalRing
  obtain ⟨i⟩ := nonempty_iso_of_retract s r (hom_ext h) hX.1
  simpa using eq_zero_of_iso_shift hfin hbdd hX.1 i.symm

include hfin hbdd hX in
lemma IsRadical.mul_right (hM : IsRadical X d M) (hM' : M' ∈ endPiece X e) :
    IsRadical X (d + e) (M * M') := by
  refine ⟨mul_mem_endPiece hM.1 hM', fun hde => ?_⟩
  let f : End X := endMk (M * M') (hde ▸ mul_mem_endPiece hM.1 hM')
  refine (isNilpotent_matrix_iff f).2 ((hX.isUnit_or_isNilpotent f).resolve_left fun hu => ?_)
  obtain ⟨g, hg⟩ := hu.exists_left_inv
  have hg' : M * M' * matrix g = X.idem := congrArg matrix hg
  have hW : M' * matrix g ∈ endPiece X (-d) := by
    have := mul_mem_endPiece hM' (matrix_mem_endPiece g)
    rwa [add_zero, show e = -d by omega] at this
  rw [Matrix.mul_assoc] at hg'
  obtain rfl := eq_zero_of_mul_eq_idem hfin hbdd hX hM.1 hW hg'
  have hnil : IsNilpotent (endMk M hM.1) := (isNilpotent_matrix_iff _).1 (hM.2 rfl)
  have : Nontrivial (End X) := ⟨⟨1, 0, hX.1⟩⟩
  refine not_isUnit_mul_of_isNilpotent hnil (endMk _ (neg_zero (G := ℤ) ▸ hW)) ?_
  rw [show endMk _ (neg_zero (G := ℤ) ▸ hW) * endMk M hM.1 = 1 from hom_ext hg']
  exact isUnit_one

include hfin hbdd hX in
lemma IsRadical.mul_left (hM : M ∈ endPiece X d) (hM' : IsRadical X e M') :
    IsRadical X (d + e) (M * M') := by
  refine ⟨mul_mem_endPiece hM hM'.1, fun hde => ?_⟩
  let f : End X := endMk (M * M') (hde ▸ mul_mem_endPiece hM hM'.1)
  refine (isNilpotent_matrix_iff f).2 ((hX.isUnit_or_isNilpotent f).resolve_left fun hu => ?_)
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  have hg' : matrix g * (M * M') = X.idem := congrArg matrix hg
  have hW : matrix g * M ∈ endPiece X (-e) := by
    have := mul_mem_endPiece (matrix_mem_endPiece g) hM
    rwa [zero_add, show d = -e by omega] at this
  rw [← Matrix.mul_assoc] at hg'
  have he := eq_zero_of_mul_eq_idem hfin hbdd hX (d := -e) hW ((neg_neg e).symm ▸ hM'.1) hg'
  obtain rfl : e = 0 := by omega
  obtain ⟨n, hn⟩ := hM'.2 rfl
  have h1 : ∀ m : ℕ, (matrix g * M) ^ (m + 1) * M' ^ (m + 1) = X.idem := fun m => by
    induction m with
    | zero => simpa using hg'
    | succ m ih =>
      rw [pow_succ, pow_succ' M', Matrix.mul_assoc, ← Matrix.mul_assoc (matrix g * M), hg']
      rw [show X.idem * M' ^ (m + 1) = M' ^ (m + 1) by
        rw [pow_succ', ← Matrix.mul_assoc, hM'.1.2.1], ih]
  exact hX.1 (hom_ext (show X.idem = 0 by rw [← h1 n, pow_succ M', hn]; simp))

end radical

/-- The endomorphism of `X ⊠ Y` of two endomorphisms of opposite degrees. -/
def boxMap (hM : M ∈ endPiece X d) (hN : N ∈ endPiece Y (-d)) : End (boxObj X Y) :=
  homMk (pairMatrix (NonUnitalAlgHom.id k (A ⊗[k] B)) M N)
    (fun i j => by
      show M i.1 j.1 ⊗ₜ[k] N i.2 j.2 ∈
        tensorPiece 𝒜 ℬ (X.deg i.1 + Y.deg i.2 - (X.deg j.1 + Y.deg j.2))
      convert tmul_mem_tensorPiece (hM.1 i.1 j.1) (hN.1 i.2 j.2) using 2
      ring)
    ((pairMatrix_mul _ X.idem M Y.idem N).trans (by rw [hM.2.1, hN.2.1]))
    ((pairMatrix_mul _ M X.idem N Y.idem).trans (by rw [hM.2.2, hN.2.2]))

lemma boxMap_mul (hM : M ∈ endPiece X d) (hN : N ∈ endPiece Y (-d)) (hM' : M' ∈ endPiece X e)
    (hN' : N' ∈ endPiece Y (-e)) :
    boxMap hM hN * boxMap hM' hN' = boxMap (mul_mem_endPiece hM' hM)
      (by rw [neg_add]; exact mul_mem_endPiece hN' hN) :=
  hom_ext (pairMatrix_mul _ M' M N' N)

/-- The endomorphisms of opposite degrees span those of `X ⊠ Y`. -/
lemma mem_span_boxMap (F : End (boxObj X Y)) :
    F ∈ Submodule.span k
      {G : End (boxObj X Y) | ∃ d M N, ∃ (hM : M ∈ endPiece X d) (hN : N ∈ endPiece Y (-d)),
        boxMap hM hN = G} := by
  let mat : End (boxObj X Y) →ₗ[k]
      Matrix (X.index × Y.index) (X.index × Y.index) (A ⊗[k] B) :=
    { toFun := fun G => matrix G
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : (matrix F : Matrix (X.index × Y.index) (X.index × Y.index) (A ⊗[k] B)) ∈
    (Submodule.span k
      {G : End (boxObj X Y) | ∃ d M N, ∃ (hM : M ∈ endPiece X d) (hN : N ∈ endPiece Y (-d)),
        boxMap hM hN = G}).map mat := by
    rw [Submodule.map_span]
    refine Submodule.span_mono (R := k)
      (M := Matrix (X.index × Y.index) (X.index × Y.index) (A ⊗[k] B)) ?_
      (mem_span_pairMatrix (matrix_mem_endPiece F))
    rintro _ ⟨d, M, hM, N, hN, rfl⟩
    rw [zero_sub] at hN
    exact ⟨boxMap hM hN, ⟨d, M, N, hM, hN, rfl⟩, rfl⟩
  obtain ⟨G, hG, he⟩ := h
  exact (hom_ext he : G = F) ▸ hG

variable (X Y) in
/-- The endomorphisms of `X ⊠ Y` that come from those of `Y`. -/
def boxRight : End Y →ₐ[k] End (boxObj X Y) where
  toFun g := boxHom (𝟙 X) g
  map_one' := hom_ext rfl
  map_mul' g g' := by
    refine hom_ext ?_
    show pairMatrix _ X.idem (matrix g' * matrix g) = _
    exact ((pairMatrix_mul _ X.idem X.idem (matrix g') (matrix g)).trans
      (by rw [X.idem_mul_idem])).symm
  map_zero' := hom_ext (map_zero (pairMatrix _ X.idem))
  map_add' g g' := hom_ext (map_add (pairMatrix _ X.idem) (matrix g) (matrix g'))
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact hom_ext (map_smul (pairMatrix _ X.idem) c Y.idem)

variable (X Y) in
/-- The span of the pairs whose first term is radical. -/
def radicalSpan : Submodule k (End (boxObj X Y)) :=
  Submodule.span k {G | ∃ d M N, ∃ (hM : IsRadical X d M) (hN : N ∈ endPiece Y (-d)),
    boxMap hM.1 hN = G}

section local_box

variable (hfin : ∀ n, (𝒜 n).FG) (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥)
  (hbdd' : ∃ b, ∀ n < b, ℬ n = ⊥) (hX : IsAbsolutelyLocal X)

omit [SetLike.GradedMonoid 𝒜] in
lemma exists_endPiece_eq_bot (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥) (X : GradedProjective 𝒜) :
    ∃ b, ∀ d < b, ∀ M ∈ endPiece X d, M = 0 := by
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨u, hu⟩ := (Set.finite_range fun p : X.index × X.index =>
    X.deg p.1 - X.deg p.2).bddAbove
  refine ⟨b - u, fun d hd M hM => Matrix.ext fun i j => ?_⟩
  have h := hM.1 i j
  have hij : X.deg i - X.deg j ≤ u := hu ⟨(i, j), rfl⟩
  rwa [hb _ (by omega), Submodule.mem_bot] at h

include hfin hbdd hbdd' hX in
/-- The radical pairs span a nilpotent subspace. -/
lemma exists_radicalSpan_pow : ∃ m, radicalSpan X Y ^ m = ⊥ := by
  let Q : ℤ → Set (End (boxObj X Y)) := fun d =>
    {G | ∃ M N, ∃ (hM : IsRadical X d M) (hN : N ∈ endPiece Y (-d)), boxMap hM.1 hN = G}
  obtain ⟨b, hb⟩ := exists_endPiece_eq_bot hbdd X
  obtain ⟨b', hb'⟩ := exists_endPiece_eq_bot hbdd' Y
  have := finiteDimensional_hom hfin X X
  have : FiniteDimensional k (End X) := this
  obtain ⟨m, hm⟩ := exists_list_prod_eq_zero Q
    (fun d e x y hx hy => by
      obtain ⟨M, N, hM, hN, rfl⟩ := hx
      obtain ⟨M', N', hM', hN', rfl⟩ := hy
      exact ⟨M' * M, N' * N, by rw [add_comm]; exact hM'.mul_right hfin hbdd hX hM.1,
        by rw [neg_add, add_comm]; exact mul_mem_endPiece hN' hN,
        (boxMap_mul hM.1 hN hM'.1 hN').symm⟩)
    (Finset.Icc b (-b')) (fun d hd x hx => by
      obtain ⟨M, N, hM, hN, rfl⟩ := hx
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with hd | hd
      · exact hom_ext (show pairMatrix _ M N = 0 by rw [hb d hd M hM.1, map_zero]; rfl)
      · exact hom_ext (show pairMatrix _ M N = 0 by rw [hb' (-d) (by omega) N hN, map_zero]; rfl))
    (Module.finrank k (End X) + 1) (fun l hl hlen => by
      suffices key : ∃ (l' : List (End X)) (g : End Y), l'.length = l.length ∧
          (∀ f ∈ l', IsNilpotent f) ∧ l.prod = End.of (boxHom l'.prod g) by
        obtain ⟨l', g, h1, h2, h3⟩ := key
        rw [h3, list_prod_eq_zero_of_isUnit_or_isNilpotent (k := k) hX.isUnit_or_isNilpotent h2
          (by omega)]
        exact hom_ext (show pairMatrix _ (0 : Matrix X.index X.index A) _ = 0 by rw [map_zero]; rfl)
      clear hlen
      induction l with
      | nil =>
        refine ⟨[], 1, rfl, by simp, ?_⟩
        rw [List.prod_nil, List.prod_nil]
        exact hom_ext rfl
      | cons x l ih =>
        obtain ⟨M, N, hM, hN, rfl⟩ := hl x (by simp)
        obtain ⟨l', g, h1, h2, h3⟩ := ih fun y hy => hl y (by simp [hy])
        refine ⟨endMk M hM.1 :: l', endMk N (neg_zero (G := ℤ) ▸ hN) * g, by simp [h1], ?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact (isNilpotent_matrix_iff _).1 (hM.2 rfl)
          · exact h2 f hf
        · rw [List.prod_cons, List.prod_cons, h3]
          exact hom_ext (pairMatrix_mul _ _ _ _ _))
  refine ⟨m, ?_⟩
  rw [radicalSpan, Submodule.span_pow, Submodule.span_eq_bot]
  intro G hG
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hG
  choose d M N hM hN he using fun t => (f t).2
  refine Eq.trans ?_ (hm (List.ofFn fun t => (d t, (f t).1)) (fun p hp => ?_) (by simp))
  · rw [List.map_ofFn]
    rfl
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨M t, N t, hM t, hN t, he t⟩

include hfin hbdd hX in
lemma mul_mem_radicalSpan (F : End (boxObj X Y)) {G : End (boxObj X Y)}
    (hG : G ∈ radicalSpan X Y) : F * G ∈ radicalSpan X Y ∧ G * F ∈ radicalSpan X Y := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨d, M, N, hM, hN, rfl⟩ := hG
    have hF := mem_span_boxMap F
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨e, M', N', hM', hN', rfl⟩ := hF
      rw [boxMap_mul, boxMap_mul]
      exact ⟨Submodule.subset_span ⟨_, _, _, hM.mul_right hfin hbdd hX hM', _, rfl⟩,
        Submodule.subset_span ⟨_, _, _, IsRadical.mul_left hfin hbdd hX hM' hM, _, rfl⟩⟩
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, mul_add]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    | smul c a _ ha =>
      rw [smul_mul_assoc, mul_smul_comm]
      exact ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  | smul c a _ ha =>
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩

include hX in
/-- Modulo radical pairs, every endomorphism of `X ⊠ Y` comes from one of `Y`. -/
lemma exists_sub_pairMap_mem (F : End (boxObj X Y)) :
    ∃ g : End Y, F - boxRight X Y g ∈ radicalSpan X Y := by
  have hF := mem_span_boxMap F
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨d, M, N, hM, hN, rfl⟩ := hF
    rcases eq_or_ne d 0 with rfl | hd
    · obtain ⟨c, hc⟩ := hX.2 (endMk M hM)
      have hM' : IsRadical X 0 (M - c • X.idem) := by
        refine ⟨sub_mem hM (Submodule.smul_mem _ c (matrix_mem_endPiece (1 : End X))), fun _ => ?_⟩
        obtain ⟨t, ht⟩ := (isNilpotent_matrix_iff _).2 hc
        refine ⟨t, ?_⟩
        rwa [Algebra.algebraMap_eq_smul_one] at ht
      refine ⟨c • endMk N (neg_zero (G := ℤ) ▸ hN),
        Submodule.subset_span ⟨0, _, N, hM', hN, hom_ext ?_⟩⟩
      show pairMatrix _ (M - c • X.idem) N = pairMatrix _ M N - pairMatrix _ X.idem (c • N)
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_smul]
      rfl
    · refine ⟨0, Submodule.subset_span ⟨d, M, N, ⟨hM, fun h => absurd h hd⟩, hN, hom_ext ?_⟩⟩
      show pairMatrix _ M N = pairMatrix _ M N - pairMatrix _ X.idem (0 : Matrix Y.index Y.index B)
      rw [map_zero]
      exact (sub_zero _).symm
  | zero => exact ⟨0, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := ha
    obtain ⟨g', hg'⟩ := hb
    refine ⟨g + g', ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem hg hg'
  | smul c a _ ha =>
    obtain ⟨g, hg⟩ := ha
    refine ⟨c • g, ?_⟩
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hg

variable (hY : IsAbsolutelyLocal Y)

include hfin hbdd hbdd' hX hY in
/-- The outer tensor product of absolutely local modules is absolutely local. -/
theorem isAbsolutelyLocal_boxObj : IsAbsolutelyLocal (boxObj X Y) := by
  refine ⟨fun h => ?_, fun F => ?_⟩
  · obtain ⟨i, j, hij⟩ : ∃ i j, X.idem i j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hX.1 (hom_ext (Matrix.ext hc))
    obtain ⟨i', j', hij'⟩ : ∃ i j, Y.idem i j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hY.1 (hom_ext (Matrix.ext hc))
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hij
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hij'
    have h0 : X.idem i j ⊗ₜ[k] Y.idem i' j' = 0 :=
      congrFun (congrFun (congrArg matrix h) (i, i')) (j, j')
    exact mul_ne_zero hφ hψ (by
      simpa using congrArg (TensorProduct.lift (LinearMap.mul k k ∘ₗ φ |>.compl₂ ψ)) h0)
  obtain ⟨g, hg⟩ := exists_sub_pairMap_mem hX F
  obtain ⟨c, t, ht⟩ := hY.2 g
  refine ⟨c, ?_⟩
  set G := boxRight X Y (g - algebraMap k (End Y) c)
  have hFG : F - algebraMap k (End (boxObj X Y)) c - G ∈ radicalSpan X Y := by
    convert hg using 1
    simp only [G, map_sub, AlgHom.commutes]
    abel
  have hGt : G ^ t = 0 := by rw [← map_pow, ht, map_zero]
  have hmem : ∀ m, (F - algebraMap k (End (boxObj X Y)) c) ^ m - G ^ m ∈ radicalSpan X Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      have e : ∀ a b a' b' : End (boxObj X Y), a * b - a' * b' =
          (a - a') * b + a' * (b - b') := fun _ _ _ _ => by rw [sub_mul, mul_sub]; abel
      rw [e]
      exact add_mem (mul_mem_radicalSpan hfin hbdd hX _ ih).2
        (mul_mem_radicalSpan hfin hbdd hX _ hFG).1
  have h := hmem t
  rw [hGt, sub_zero] at h
  obtain ⟨m, hm⟩ := exists_radicalSpan_pow (Y := Y) hfin hbdd hbdd' hX
  refine ⟨t * m, ?_⟩
  have := Submodule.pow_mem_pow _ h m
  rwa [hm, Submodule.mem_bot, ← pow_mul] at this

end local_box

end GradedProjective

end Canon

end
