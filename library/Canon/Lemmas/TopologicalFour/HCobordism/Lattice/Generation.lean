/-
Isometries of diagonal forms plus hyperbolic pairs as products of shears.
-/
import Canon.Lemmas.TopologicalFour.HCobordism.Lattice.Eichler
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination

/-!
# Generation by shears

Let `L` be the orthogonal sum of hyperbolic pairs, at least two, and of vectors `p k` of square
`±1`.  Every isometry of `L` is, up to a product of shears, an automorphism fixing all these
vectors apart from a sign of one `p k` and one of the four automorphisms of one hyperbolic pair.
-/

noncomputable section

namespace TopologicalFour

variable {L ι κ : Type*} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L} {e f : ι → L}

/-- The vectors orthogonal to a set. -/
def orthTo (B : LinearMap.BilinForm ℤ L) (S : Set L) : Submodule ℤ L :=
  ⨅ s ∈ S, LinearMap.ker (B s)

/-- Membership of the orthogonal of a set. -/
theorem mem_orthTo {S : Set L} {x : L} : x ∈ orthTo B S ↔ ∀ s ∈ S, B s x = 0 := by
  simp [orthTo]

/-- An isometry moving each vector of `S` at most by a sign preserves the orthogonal of `S`. -/
theorem apply_mem_orthTo_iff {S : Set L} {φ : L ≃ₗ[ℤ] L}
    (hφ : ∀ x y, B (φ x) (φ y) = B x y) (hS : ∀ s ∈ S, φ s = s ∨ φ s = -s) {x : L} :
    φ x ∈ orthTo B S ↔ x ∈ orthTo B S := by
  simp only [mem_orthTo]
  refine forall₂_congr fun s hs => ?_
  rcases hS s hs with h | h <;> conv_rhs => rw [← hφ s x, h]
  simp

/-- A subfamily of hyperbolic pairs. -/
theorem HyperbolicPairs.comp (hp : HyperbolicPairs B e f) {ν : Type*} {r : ν → ι}
    (hr : Function.Injective r) : HyperbolicPairs B (e ∘ r) (f ∘ r) :=
  ⟨fun _ _ => hp.left _ _, fun _ _ => hp.right _ _, fun _ => hp.pair _,
    fun _ _ h => hp.orth _ _ (hr.ne h)⟩

/-- Inside the orthogonal of `S`, with two pairs there, shears carry the image under `φ` of a
vector with a dual of even square back to the vector and fix `S`. -/
theorem exists_mem_shearGroup_fix_vector (hB : B.IsSymm) (hp : HyperbolicPairs B e f) {i j : ι}
    (hij : i ≠ j) {S : Set L} (hi : e i ∈ orthTo B S ∧ f i ∈ orthTo B S)
    (hj : e j ∈ orthTo B S ∧ f j ∈ orthTo B S) {φ : L ≃ₗ[ℤ] L}
    (hφ : ∀ x y, B (φ x) (φ y) = B x y) (hS : ∀ s ∈ S, φ s = s ∨ φ s = -s) {v w : L}
    (hv : v ∈ orthTo B S) (hw : w ∈ orthTo B S) (hvw : B v w = 1) (hww : Even (B w w)) :
    ∃ g ∈ shearGroup B ⊤ e f, (∀ s ∈ S, g (φ s) = φ s) ∧ g (φ v) = v := by
  have hr : Function.Injective ![i, j] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  have he : ∀ k, (e ∘ ![i, j]) k ∈ orthTo B S := fun k => by fin_cases k <;> simp [hi.1, hj.1]
  have hf : ∀ k, (f ∘ ![i, j]) k ∈ orthTo B S := fun k => by fin_cases k <;> simp [hi.2, hj.2]
  obtain ⟨g, hg, hgv⟩ := exists_mem_shearGroup_apply_eq hB (hp.comp hr) he hf
    (show (0 : Fin 2) ≠ 1 by decide) ((apply_mem_orthTo_iff hφ hS).2 hv) hv
    ((apply_mem_orthTo_iff hφ hS).2 hw) hw (by rw [hφ, hvw]) hvw (by rw [hφ]; exact hww) hww
    (hφ v v)
  refine ⟨g, shearGroup_mono le_top (shearGroup_comp_le _ hg), fun s hs => ?_, hgv⟩
  refine apply_eq_of_mem_shearGroup he hf hg fun y hy => ?_
  rcases hS s hs with h | h <;> simp [h, mem_orthTo.1 hy s hs]

/-- Inside the orthogonal of `S`, with two pairs there, shears carry the image under `φ` of a
pair back to the pair and fix `S`. -/
theorem exists_mem_shearGroup_fix_pair (hB : B.IsSymm) (hp : HyperbolicPairs B e f) {i j l : ι}
    (hij : i ≠ j) {S : Set L} (hi : e i ∈ orthTo B S ∧ f i ∈ orthTo B S)
    (hj : e j ∈ orthTo B S ∧ f j ∈ orthTo B S) (hl : e l ∈ orthTo B S ∧ f l ∈ orthTo B S)
    {φ : L ≃ₗ[ℤ] L} (hφ : ∀ x y, B (φ x) (φ y) = B x y)
    (hS : ∀ s ∈ S, φ s = s ∨ φ s = -s) :
    ∃ g ∈ shearGroup B ⊤ e f,
      (∀ s ∈ S, g (φ s) = φ s) ∧ g (φ (e l)) = e l ∧ g (φ (f l)) = f l := by
  obtain ⟨g, hg, hgS, hge⟩ := exists_mem_shearGroup_fix_vector hB hp hij hi hj hφ hS hl.1 hl.2
    (hp.pair l) (by simp [hp.right])
  have hψ : ∀ x y, B ((g * φ) x) ((g * φ) y) = B x y := fun x y => by
    simp [apply_apply_of_mem_shearGroup hB hp hg, hφ]
  have hψS : ∀ s ∈ S, (g * φ) s = s ∨ (g * φ) s = -s := fun s hs => by
    simpa [hgS s hs] using hS s hs
  set z := (g * φ) (f l) with hz
  have hzS : z ∈ orthTo B S := (apply_mem_orthTo_iff hψ hψS).2 hl.2
  have hze : B (e l) z = 1 := by
    have := hψ (e l) (f l)
    rwa [show (g * φ) (e l) = e l from hge, hp.pair] at this
  have hzz : B z z = 0 := by rw [hz, hψ, hp.right]
  set a := z - f l - B z (f l) • e l with ha
  have haS : a ∈ orthTo B S :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hzS hl.2) (Submodule.smul_mem _ _ hl.1)
  obtain ⟨k, hk, hkx⟩ := exists_mem_shearGroup_left (N := orthTo B S) (q := -B z (f l)) hB hp haS
    (i := l) (by simp [ha, hp.left, hp.pair, hze])
    (by simp [ha, hp.right, hp.pair' hB, hB.eq (f l) z])
    (by
      simp [ha, hp.left, hp.right, hp.pair, hp.pair' hB, hzz, hB.eq (f l) z, hB.eq z (e l), hze]
      ring)
  refine ⟨k * g, mul_mem (shearGroup_mono le_top hk) hg, fun s hs => ?_, ?_, ?_⟩
  · rw [LinearEquiv.mul_apply, hgS s hs, hkx]
    apply shearMap_eq_self <;> rcases hS s hs with h | h <;>
      simp [h, mem_orthTo.1 hl.1 s hs, mem_orthTo.1 haS s hs]
  · rw [LinearEquiv.mul_apply, hge, hkx]
    apply shearMap_eq_self <;> simp [ha, hp.left, hp.pair, hze]
  · rw [LinearEquiv.mul_apply, show g (φ (f l)) = z from rfl, hkx, shearMap_apply]
    simp [ha, hzz, hB.eq z (e l), hze]
    module

/-- Inside `N` spanned by two pairs and a vector `p` of square `±1`, shears carry to `±p` each
vector of that square which pairs evenly with every vector of even square. -/
theorem exists_mem_shearGroup_characteristic (hB : B.IsSymm) (hp : HyperbolicPairs B e f)
    {N : Submodule ℤ L} (he : ∀ k, e k ∈ N) (hf : ∀ k, f k ∈ N) {i j : ι} (hij : i ≠ j)
    {p : L} {s : ℤ} (hs : IsUnit s) (hpN : p ∈ N) (hpp : B p p = s)
    (hpo : ∀ k, B (e k) p = 0 ∧ B (f k) p = 0)
    (hspan : ∀ x ∈ N, x = B x (f i) • e i + B x (e i) • f i + B x (f j) • e j +
      B x (e j) • f j + (s * B x p) • p)
    {v : L} (hv : v ∈ N) (hvv : B v v = s)
    (hchar : ∀ y ∈ N, Even (B y y) → Even (B v y)) :
    ∃ g ∈ shearGroup B N e f, g v = p ∨ g v = -p := by
  classical
  have hss : s * s = 1 := Int.isUnit_mul_self hs
  have sq : ∀ x ∈ N, B x x = 2 * (B x (f i) * B x (e i)) + 2 * (B x (f j) * B x (e j)) +
      s * (B x p * B x p) := fun x hx => by
    conv_lhs => arg 2; rw [hspan x hx]
    simp
    ring
  rcases em (∀ g ∈ shearGroup B N e f, B (g v) (f i) = 0) with h0 | h0
  · obtain ⟨g₁, hg₁, hx₁⟩ := exists_move_left_left hB hp he hij 1
    obtain ⟨g₂, hg₂, hx₂⟩ := exists_move_left_right hB hp hf hij 1
    have hd : B v (e j) = 0 := by
      simpa [(hx₁ v).1, show B v (f i) = 0 from h0 1 (one_mem _)] using h0 g₁ hg₁
    have hc : B v (f j) = 0 := by
      simpa [(hx₂ v).1, show B v (f i) = 0 from h0 1 (one_mem _)] using h0 g₂ hg₂
    have hb : B v (e i) = 0 := by
      have := h0 (g₂ * g₁) (mul_mem hg₂ hg₁)
      rw [LinearEquiv.mul_apply, (hx₂ _).1, (hx₁ v).1, (hx₁ v).2.2.2,
        show B v (f i) = 0 from h0 1 (one_mem _), hd, hc] at this
      linarith
    have hvp : v = (s * B v p) • p := by
      conv_lhs => rw [hspan v hv, show B v (f i) = 0 from h0 1 (one_mem _), hd, hc, hb]
      simp
    have hunit : IsUnit (B v p * B v p) := by
      have h := sq v hv
      rw [hvv, show B v (f i) = 0 from h0 1 (one_mem _), hd] at h
      rw [show B v p * B v p = 1 by linear_combination -s * h + (1 - B v p * B v p) * hss]
      exact isUnit_one
    refine ⟨1, one_mem _, ?_⟩
    rcases Int.isUnit_iff.1 (hs.mul (IsUnit.mul_iff.1 hunit).1) with h | h
    · exact .inl (by simpa [h] using hvp)
    · exact .inr (by simpa [h] using hvp)
  push Not at h0
  obtain ⟨g', hg', hne'⟩ := h0
  have hex : ∃ n, ∃ g ∈ shearGroup B N e f, B (g v) (f i) ≠ 0 ∧ (B (g v) (f i)).natAbs = n :=
    ⟨_, g', hg', hne', rfl⟩
  obtain ⟨g₀, hg₀, hne₀, hn₀⟩ := Nat.find_spec hex
  have hmin : ∀ g ∈ shearGroup B N e f, B (g v) (f i) ≠ 0 →
      (B (g₀ v) (f i)).natAbs ≤ (B (g v) (f i)).natAbs := fun g hg h =>
    hn₀.symm ▸ Nat.find_min' hex ⟨g, hg, h, rfl⟩
  have hdvd : ∀ g ∈ shearGroup B N e f, B (g v) (f i) = B (g₀ v) (f i) →
      B (g₀ v) (f i) ∣ B (g v) (e j) ∧ B (g₀ v) (f i) ∣ B (g v) (f j) ∧
        B (g₀ v) (f i) ∣ B (g v) (e i) := fun g hg hgα => by
    have := dvd_of_forall_natAbs_le hB hp he hf hij (x := g v) (hgα ▸ hne₀) fun k hk h => by
      rw [hgα]
      simpa [LinearEquiv.mul_apply] using hmin (k * g) (mul_mem hk hg)
        (by simpa [LinearEquiv.mul_apply] using h)
    rwa [hgα] at this
  set x := g₀ v with hx
  set α := B x (f i) with hα
  have hxN : x ∈ N := apply_mem_of_mem_shearGroup he hf hg₀ hv
  have hsq := sq x hxN
  rw [hx, apply_apply_of_mem_shearGroup hB hp hg₀, hvv, ← hx, ← hα] at hsq
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -⟩ := hdvd g₀ hg₀ rfl
  rw [← hx] at ha hb
  set c := B x p with hc
  obtain ⟨k, hk, hkx⟩ := exists_mem_shearGroup_left (N := N) (q := 2 * s) hB hp
    (a := (2 : ℤ) • p) (i := j) (N.smul_mem _ hpN) (by simp [(hpo j).1]) (by simp [(hpo j).2])
    (by simp [hpp])
  have h2c : α ∣ 2 * c := by
    obtain ⟨a', ha'⟩ := (hdvd (k * g₀) (mul_mem hk hg₀) (by
      simp [hkx, shearMap_apply, ← hx, hp.orth j i hij.symm, hB.eq p (f i), (hpo i).2, ← hα])).2.1
    simp [hkx, shearMap_apply, ← hx, hp.pair, hb, hB.eq p (f j), (hpo j).2, ← hc, ha] at ha'
    exact ⟨a' - b + 2 * a * s, by linarith⟩
  have hcop : IsCoprime α c :=
    ⟨2 * s * (B x (e i) + b * B x (e j)), c, by
      rw [hb] at hsq
      linear_combination -s * hsq + (1 - c * c) * hss⟩
  have h2 : α ∣ 2 := hcop.dvd_of_dvd_mul_right h2c
  have hαe : Even α := by
    rw [hα, hx]
    have := hchar (g₀⁻¹ (f i)) (apply_mem_of_mem_shearGroup he hf (inv_mem hg₀) (hf i))
      (by
        rw [apply_apply_of_mem_shearGroup hB hp (inv_mem hg₀), hp.right]
        exact Even.zero)
    rw [← apply_apply_of_mem_shearGroup hB hp hg₀ v] at this
    simpa [← LinearEquiv.mul_apply] using this
  have hα2 : α = 2 ∨ α = -2 := by
    obtain ⟨r, hr⟩ := hαe
    have := Int.le_of_dvd two_pos h2
    have := Int.le_of_dvd two_pos (show -α ∣ 2 from neg_dvd.2 h2)
    omega
  have hcodd : Odd c := by
    rcases Int.even_or_odd c with ⟨r, hr⟩ | h
    · obtain ⟨m, n, hmn⟩ := hcop
      rcases hα2 with h | h <;> rw [h, hr] at hmn <;> ring_nf at hmn <;> omega
    · exact h
  obtain ⟨c', hc', m, hm⟩ : ∃ c', IsUnit c' ∧ ∃ m, c - c' = 4 * m := by
    obtain ⟨r, hr⟩ := hcodd
    rcases Int.even_or_odd r with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨1, isUnit_one, n, by rw [hr, hn]; ring⟩
    · exact ⟨-1, isUnit_one.neg, n + 1, by rw [hr, hn]; ring⟩
  have hαα : α * α = 4 := by rcases hα2 with h | h <;> rw [h] <;> norm_num
  have hα0 : α ≠ 0 := hne₀
  -- one shear leaves `α • e i + (s * c') • p`, a second one removes `α • e i`
  obtain ⟨g₁, hg₁, hgx₁⟩ := exists_mem_shearGroup_right (N := N)
    (q := a * b + 2 * m ^ 2 * s) hB hp
    (a := b • e j + a • f j + (s * (α * m)) • p) (i := i)
    (N.add_mem (N.add_mem (N.smul_mem _ (he j)) (N.smul_mem _ (hf j))) (N.smul_mem _ hpN))
    (by simp [hp.left, hp.orth i j hij, (hpo i).1])
    (by simp [hp.right, hp.orth' hB hij.symm, (hpo i).2])
    (by
      simp [hp.left, hp.right, hp.pair, hp.pair' hB, hpp, (hpo j).1, (hpo j).2,
        hB.eq p (e j), hB.eq p (f j)]
      linear_combination (s * m ^ 2 * α * α) * hss + (s * m ^ 2) * hαα)
  set y := g₁ x with hy
  have hyN : y ∈ N := apply_mem_of_mem_shearGroup he hf hg₁ hxN
  have hyf : B y (f i) = α := by
    simp [hy, hgx₁, shearMap_apply, hp.right, hp.orth' hB hij.symm,
      hB.eq p (f i), (hpo i).2, hB.eq (e j) (f i), ← hα]
  have hye : B y (e j) = 0 := by
    simp [hy, hgx₁, shearMap_apply, hp.left, hp.orth' hB hij.symm, hp.pair' hB,
      hB.eq p (e j), (hpo j).1, ← hα, ha]
  have hyf' : B y (f j) = 0 := by
    simp [hy, hgx₁, shearMap_apply, hp.right, hp.pair, hB.eq p (f j), (hpo j).2, ← hα, hb]
  have hyp : B y p = c' := by
    simp [hy, hgx₁, shearMap_apply, hpp, (hpo i).2, (hpo j).1, (hpo j).2, ← hα, ← hc]
    linear_combination hm - (α * α * m) * hss - m * hαα
  have hye' : B y (e i) = 0 := by
    have h := sq y hyN
    rw [hy, apply_apply_of_mem_shearGroup hB hp hg₁, hx,
      apply_apply_of_mem_shearGroup hB hp hg₀, hvv, ← hx, ← hy, hyf, hye, hyf', hyp,
      Int.isUnit_mul_self hc'] at h
    have : α * B y (e i) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hα0
  have hyeq : y = α • e i + (s * c') • p := by
    conv_lhs => rw [hspan y hyN, hyf, hye, hyf', hye', hyp]
    simp
  obtain ⟨g₂, hg₂, hgx₂⟩ := exists_mem_shearGroup_left (N := N) (q := 2 * s) hB hp
    (a := (-(α * c')) • p) (i := i) (N.smul_mem _ hpN) (by simp [(hpo i).1])
    (by simp [(hpo i).2])
    (by
      simp [hpp]
      linear_combination (s * c' * c') * hαα + (4 * s) * Int.isUnit_mul_self hc')
  refine ⟨g₂ * g₁ * g₀, mul_mem (mul_mem hg₂ hg₁) hg₀, ?_⟩
  have hfin : g₂ y = (s * c') • p := by
    rw [hgx₂, shearMap_apply, hye', hyeq]
    simp [hpp, (hpo i).1]
    rw [show s * c' * (α * c' * s) = α by
      linear_combination (α * c' * c') * hss + α * Int.isUnit_mul_self hc']
    module
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← hx, ← hy, hfin]
  rcases Int.isUnit_iff.1 (hs.mul hc') with h | h <;> simp [h]

/-- Orthonormal vectors and hyperbolic pairs which nothing but `0` is orthogonal to. -/
structure DiagonalHyperbolic (B : LinearMap.BilinForm ℤ L) (e f : ι → L) (p : κ → L)
    (s : κ → ℤ) : Prop where
  /-- The pairs are hyperbolic. -/
  pairs : HyperbolicPairs B e f
  /-- The squares are signs. -/
  unit : ∀ k, IsUnit (s k)
  /-- The squares of the single vectors. -/
  square : ∀ k, B (p k) (p k) = s k
  /-- The single vectors are orthogonal to one another. -/
  single : ∀ k k', k ≠ k' → B (p k) (p k') = 0
  /-- The single vectors are orthogonal to the pairs. -/
  mixed : ∀ l k, B (e l) (p k) = 0 ∧ B (f l) (p k) = 0
  /-- Nothing else is orthogonal to all of them. -/
  complete : ∀ x, (∀ l, B x (e l) = 0) → (∀ l, B x (f l) = 0) → (∀ k, B x (p k) = 0) → x = 0

variable {p : κ → L} {s : κ → ℤ} [Finite ι] [Finite κ]

/-- Shears carry an isometry to one fixing all pairs but two and all single vectors but one. -/
private theorem exists_mem_shearGroup_fix_others (hB : B.IsSymm)
    (h : DiagonalHyperbolic B e f p s) {i j : ι} (hij : i ≠ j) {φ : L ≃ₗ[ℤ] L}
    (hφ : ∀ x y, B (φ x) (φ y) = B x y) :
    ∃ g ∈ shearGroup B ⊤ e f, (∀ l, l ≠ i → l ≠ j → g (φ (e l)) = e l ∧ g (φ (f l)) = f l) ∧
      ∀ k₀ : κ, ∃ g' ∈ shearGroup B ⊤ e f,
        (∀ l, l ≠ i → l ≠ j → g' (φ (e l)) = e l ∧ g' (φ (f l)) = f l) ∧
        ∀ k, k ≠ k₀ → g' (φ (p k)) = p k := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hp := h.pairs
  have key : ∀ T : Finset ι, i ∉ T → j ∉ T → ∃ g ∈ shearGroup B ⊤ e f,
      ∀ l ∈ T, g (φ (e l)) = e l ∧ g (φ (f l)) = f l := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ _ => ⟨1, one_mem _, by simp⟩
    | insert l T hlT ih =>
      intro hiT hjT
      simp only [Finset.mem_insert, not_or] at hiT hjT
      obtain ⟨g, hg, hgT⟩ := ih hiT.2 hjT.2
      have hmem : ∀ m, m ∉ T → e m ∈ orthTo B (e '' T ∪ f '' T) ∧
          f m ∈ orthTo B (e '' T ∪ f '' T) := fun m hm => by
        constructor <;> rw [mem_orthTo] <;> rintro x (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;>
          have hnm : n ≠ m := (fun h => hm (h ▸ hn))
        · exact hp.left _ _
        · exact hp.orth' hB hnm.symm
        · exact hp.orth n m hnm
        · exact hp.right _ _
      obtain ⟨k, hk, hkS, hke, hkf⟩ := exists_mem_shearGroup_fix_pair hB hp hij
        (hmem i hiT.2) (hmem j hjT.2) (hmem l hlT) (φ := g * φ)
        (fun x y => by simp [apply_apply_of_mem_shearGroup hB hp hg, hφ])
        (by rintro x (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> simp [hgT n hn])
      refine ⟨k * g, mul_mem hk hg, fun n hn => ?_⟩
      rcases Finset.mem_insert.1 hn with rfl | hn
      · exact ⟨hke, hkf⟩
      · have h₁ := hkS (e n) (.inl ⟨n, hn, rfl⟩)
        have h₂ := hkS (f n) (.inr ⟨n, hn, rfl⟩)
        simp only [LinearEquiv.mul_apply, (hgT n hn).1, (hgT n hn).2] at h₁ h₂ ⊢
        exact ⟨h₁, h₂⟩
  obtain ⟨g, hg, hgT⟩ := key (Finset.univ \ {i, j}) (by simp) (by simp)
  have hgo : ∀ l, l ≠ i → l ≠ j → g (φ (e l)) = e l ∧ g (φ (f l)) = f l := fun l h₁ h₂ =>
    hgT l (by simp [h₁, h₂])
  refine ⟨g, hg, hgo, fun k₀ => ?_⟩
  have key' : ∀ U : Finset κ, k₀ ∉ U → ∃ g' ∈ shearGroup B ⊤ e f,
      (∀ l, l ≠ i → l ≠ j → g' (φ (e l)) = e l ∧ g' (φ (f l)) = f l) ∧
        ∀ k ∈ U, g' (φ (p k)) = p k := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨g, hg, hgo, by simp⟩
    | insert m U hmU ih =>
      intro hkU
      simp only [Finset.mem_insert, not_or] at hkU
      obtain ⟨k, hk, hko, hkp⟩ := ih hkU.2
      set S : Set L := e '' {l | l ≠ i ∧ l ≠ j} ∪ f '' {l | l ≠ i ∧ l ≠ j} ∪ p '' U with hS
      have hmem : ∀ l, (l = i ∨ l = j) → e l ∈ orthTo B S ∧ f l ∈ orthTo B S := fun l hl => by
        constructor <;> rw [mem_orthTo] <;>
          rintro x ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
        · exact hp.left _ _
        · exact hp.orth' hB (by rcases hl with rfl | rfl <;> [exact hn.1.symm; exact hn.2.symm])
        · rw [hB.eq]; exact (h.mixed _ _).1
        · exact hp.orth n l (by rcases hl with rfl | rfl <;> [exact hn.1; exact hn.2])
        · exact hp.right _ _
        · rw [hB.eq]; exact (h.mixed _ _).2
      have hpm : ∀ n, n ∉ U → p n ∈ orthTo B S := fun n hn => by
        rw [mem_orthTo]
        rintro x ((⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨a, ha, rfl⟩)
        · exact (h.mixed _ _).1
        · exact (h.mixed _ _).2
        · exact h.single a n fun hh => hn (hh ▸ ha)
      obtain ⟨k', hk', hkS, hkv⟩ := exists_mem_shearGroup_fix_vector hB hp hij
        (hmem i (.inl rfl)) (hmem j (.inr rfl)) (φ := k * φ)
        (fun x y => by simp [apply_apply_of_mem_shearGroup hB hp hk, hφ])
        (by
          rintro x ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
          · simp [hko n hn.1 hn.2]
          · simp [hko n hn.1 hn.2]
          · simp [hkp n hn])
        (hpm m hmU) (w := s m • p m + p k₀)
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hpm m hmU)) (hpm k₀ hkU.2))
        (by
          simp [h.square, h.single m k₀ (Ne.symm hkU.1), Int.isUnit_mul_self (h.unit m)])
        (by
          simp [h.square, h.single m k₀ (Ne.symm hkU.1), h.single k₀ m hkU.1]
          rcases Int.isUnit_iff.1 (h.unit m) with a | a <;>
            rcases Int.isUnit_iff.1 (h.unit k₀) with b | b <;> rw [a, b] <;> decide)
      refine ⟨k' * k, mul_mem hk' hk, fun n hni hnj => ?_, fun n hn => ?_⟩
      · have h₁ := hkS (e n) (.inl (.inl ⟨n, ⟨hni, hnj⟩, rfl⟩))
        have h₂ := hkS (f n) (.inl (.inr ⟨n, ⟨hni, hnj⟩, rfl⟩))
        simp only [LinearEquiv.mul_apply, (hko n hni hnj).1, (hko n hni hnj).2] at h₁ h₂ ⊢
        exact ⟨h₁, h₂⟩
      rcases Finset.mem_insert.1 hn with rfl | hn
      · exact hkv
      · have h₁ := hkS (p n) (.inr ⟨n, hn, rfl⟩)
        simp only [LinearEquiv.mul_apply, hkp n hn] at h₁ ⊢
        exact h₁
  obtain ⟨g', hg', h₁, h₂⟩ := key' (Finset.univ.erase k₀) (by simp)
  exact ⟨g', hg', h₁, fun k hk => h₂ k (by simp [hk])⟩

/-- **Generation of the isometries.**  With at least two hyperbolic pairs, every isometry is,
after shears, one which fixes each pair other than `j`, sends each single vector to itself or its
negative and acts on pair `j` by one of its four automorphisms. -/
theorem exists_mem_shearGroup_mul_standard (hB : B.IsSymm) (h : DiagonalHyperbolic B e f p s)
    {i j : ι} (hij : i ≠ j) {φ : L ≃ₗ[ℤ] L} (hφ : ∀ x y, B (φ x) (φ y) = B x y) :
    ∃ g ∈ shearGroup B ⊤ e f,
      (∀ l, l ≠ j → g (φ (e l)) = e l ∧ g (φ (f l)) = f l) ∧
      (∀ k, g (φ (p k)) = p k ∨ g (φ (p k)) = -p k) ∧
      (g (φ (e j)) = e j ∧ g (φ (f j)) = f j ∨ g (φ (e j)) = -e j ∧ g (φ (f j)) = -f j ∨
        g (φ (e j)) = f j ∧ g (φ (f j)) = e j ∨ g (φ (e j)) = -f j ∧ g (φ (f j)) = -e j) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hp := h.pairs
  set M : Set ι := {l | l ≠ i ∧ l ≠ j}
  -- all single vectors up to sign
  obtain ⟨g, hg, hgM, hgp⟩ : ∃ g ∈ shearGroup B ⊤ e f,
      (∀ l ∈ M, g (φ (e l)) = e l ∧ g (φ (f l)) = f l) ∧
        ∀ k, g (φ (p k)) = p k ∨ g (φ (p k)) = -p k := by
    obtain ⟨g, hg, hgo, hgk⟩ := exists_mem_shearGroup_fix_others hB h hij hφ
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
    · exact ⟨g, hg, fun l hl => hgo l hl.1 hl.2, fun k => isEmptyElim k⟩
    obtain ⟨g', hg', hgo', hgp'⟩ := hgk k₀
    set ψ := g' * φ with hψ
    have hψiso : ∀ x y, B (ψ x) (ψ y) = B x y := fun x y => by
      simp [hψ, apply_apply_of_mem_shearGroup hB hp hg', hφ]
    set S : Set L := e '' M ∪ f '' M ∪ p '' {k₀}ᶜ with hS
    have hψS : ∀ x ∈ S, ψ x = x ∨ ψ x = -x := by
      rintro x ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
      · exact .inl (hgo' n hn.1 hn.2).1
      · exact .inl (hgo' n hn.1 hn.2).2
      · exact .inl (hgp' n hn)
    set r : Fin 2 → ι := ![i, j]
    have hr : Function.Injective r := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [r]
    have hrM : ∀ a, ∀ n ∈ M, n ≠ r a := fun a n hn => by
      fin_cases a <;> simp [r, hn.1, hn.2]
    have hpk : p k₀ ∈ orthTo B S := by
      rw [mem_orthTo]
      rintro x ((⟨n, -, rfl⟩ | ⟨n, -, rfl⟩) | ⟨n, hn, rfl⟩)
      · exact (h.mixed _ _).1
      · exact (h.mixed _ _).2
      · exact h.single n k₀ hn
    have he : ∀ a, (e ∘ r) a ∈ orthTo B S := fun a => by
      rw [mem_orthTo]
      rintro x ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
      · exact hp.left _ _
      · exact hp.orth' hB (hrM a n hn).symm
      · rw [hB.eq]; exact (h.mixed _ _).1
    have hf : ∀ a, (f ∘ r) a ∈ orthTo B S := fun a => by
      rw [mem_orthTo]
      rintro x ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
      · exact hp.orth n (r a) (hrM a n hn)
      · exact hp.right _ _
      · rw [hB.eq]; exact (h.mixed _ _).2
    have hspan : ∀ x ∈ orthTo B S, x = B x (f i) • e i + B x (e i) • f i + B x (f j) • e j +
        B x (e j) • f j + (s k₀ * B x (p k₀)) • p k₀ := by
      intro x hx
      rw [mem_orthTo] at hx
      rw [← sub_eq_zero]
      refine h.complete _ (fun l => ?_) (fun l => ?_) fun k => ?_
      · rcases eq_or_ne l i with rfl | hli
        · simp [hp.left, hp.orth' hB hij, hp.pair' hB, hB.eq (p k₀) (e l), (h.mixed l k₀).1]
        rcases eq_or_ne l j with rfl | hlj
        · simp [hp.left, hp.orth' hB hij.symm, hp.pair' hB, hB.eq (p k₀) (e l),
            (h.mixed l k₀).1]
        · simp [hp.left, hp.orth' hB hli, hp.orth' hB hlj, hB.eq (p k₀) (e l), (h.mixed l k₀).1,
            hB.eq x (e l), hx _ (.inl (.inl ⟨l, ⟨hli, hlj⟩, rfl⟩))]
      · rcases eq_or_ne l i with rfl | hli
        · simp [hp.right, hp.orth j l hij.symm, hp.pair, hB.eq (p k₀) (f l), (h.mixed l k₀).2]
        rcases eq_or_ne l j with rfl | hlj
        · simp [hp.right, hp.orth i l hij, hp.pair, hB.eq (p k₀) (f l), (h.mixed l k₀).2]
        · simp [hp.right, hp.orth i l hli.symm, hp.orth j l hlj.symm, hB.eq (p k₀) (f l),
            (h.mixed l k₀).2, hB.eq x (f l), hx _ (.inl (.inr ⟨l, ⟨hli, hlj⟩, rfl⟩))]
      · rcases eq_or_ne k k₀ with rfl | hk
        · simp [(h.mixed i k).1, (h.mixed i k).2, (h.mixed j k).1, (h.mixed j k).2, h.square,
            mul_comm (s k) (B x (p k)), mul_assoc, Int.isUnit_mul_self (h.unit k)]
        · simp [(h.mixed i k).1, (h.mixed i k).2, (h.mixed j k).1, (h.mixed j k).2,
            h.single k₀ k hk.symm, hB.eq x (p k), hx _ (.inr ⟨k, hk, rfl⟩)]
    obtain ⟨k, hk, hkv⟩ := exists_mem_shearGroup_characteristic hB (hp.comp hr) he hf
      (show (0 : Fin 2) ≠ 1 by decide) (h.unit k₀) hpk (h.square k₀)
      (fun a => h.mixed (r a) k₀) (by simpa [r] using hspan)
      ((apply_mem_orthTo_iff hψiso hψS).2 hpk) (by rw [hψiso, h.square]) fun y hy hyy => by
        have hy' : ψ.symm y ∈ orthTo B S :=
          (apply_mem_orthTo_iff hψiso hψS).1 (by simpa using hy)
        rw [← ψ.apply_symm_apply y, hψiso] at hyy ⊢
        set z := ψ.symm y
        rw [hspan z hy'] at hyy
        simp [hp.left, hp.right, hp.pair, hp.pair' hB, hp.orth i j hij, hp.orth j i hij.symm,
          hp.orth' hB hij, hp.orth' hB hij.symm, (h.mixed i k₀).1, (h.mixed i k₀).2,
          (h.mixed j k₀).1, (h.mixed j k₀).2, hB.eq (p k₀) (e i), hB.eq (p k₀) (f i),
          hB.eq (p k₀) (e j), hB.eq (p k₀) (f j), h.square] at hyy
        rw [hB.eq]
        rcases Int.isUnit_iff.1 (h.unit k₀) with a | a <;>
          simpa [a, parity_simps, or_comm] using hyy
    have hkfix : ∀ x ∈ S, k (ψ x) = ψ x := fun x hx =>
      apply_eq_of_mem_shearGroup he hf hk fun y hy => by
        rcases hψS x hx with a | a <;> simp [a, mem_orthTo.1 hy x hx]
    refine ⟨k * g', mul_mem (shearGroup_mono le_top (shearGroup_comp_le _ hk)) hg',
      fun l hl => ?_, fun m => ?_⟩
    · have h₁ := hkfix _ (.inl (.inl ⟨l, hl, rfl⟩))
      have h₂ := hkfix _ (.inl (.inr ⟨l, hl, rfl⟩))
      simp only [hψ, LinearEquiv.mul_apply, (hgo' l hl.1 hl.2).1,
        (hgo' l hl.1 hl.2).2] at h₁ h₂ ⊢
      exact ⟨h₁, h₂⟩
    · rcases eq_or_ne m k₀ with rfl | hm
      · exact hkv
      · have h₁ := hkfix _ (.inr ⟨m, hm, rfl⟩)
        simp only [hψ, LinearEquiv.mul_apply, hgp' m hm] at h₁ ⊢
        exact .inl h₁
  -- pair `i`, and then pair `j`
  set S : Set L := e '' M ∪ f '' M ∪ Set.range p
  have hmem : ∀ l, (l = i ∨ l = j) → e l ∈ orthTo B S ∧ f l ∈ orthTo B S := fun l hl => by
    constructor <;> rw [mem_orthTo] <;> rintro x ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, rfl⟩)
    · exact hp.left _ _
    · exact hp.orth' hB (by rcases hl with rfl | rfl <;> [exact hn.1.symm; exact hn.2.symm])
    · rw [hB.eq]; exact (h.mixed _ _).1
    · exact hp.orth n l (by rcases hl with rfl | rfl <;> [exact hn.1; exact hn.2])
    · exact hp.right _ _
    · rw [hB.eq]; exact (h.mixed _ _).2
  obtain ⟨k, hk, hkS, hke, hkf⟩ := exists_mem_shearGroup_fix_pair hB hp hij (hmem i (.inl rfl))
    (hmem j (.inr rfl)) (hmem i (.inl rfl)) (φ := g * φ)
    (fun x y => by simp [apply_apply_of_mem_shearGroup hB hp hg, hφ])
    (by
      rintro x ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, rfl⟩)
      · exact .inl (hgM n hn).1
      · exact .inl (hgM n hn).2
      · exact hgp n)
  simp only [LinearEquiv.mul_apply] at hkS hke hkf
  set χ := k * g * φ with hχ
  have hiso : ∀ x y, B (χ x) (χ y) = B x y := fun x y => by
    simp [hχ, apply_apply_of_mem_shearGroup hB hp hk, apply_apply_of_mem_shearGroup hB hp hg, hφ]
  have hother : ∀ l, l ≠ j → χ (e l) = e l ∧ χ (f l) = f l := fun l hl => by
    rcases eq_or_ne l i with rfl | hli
    · exact ⟨hke, hkf⟩
    · exact ⟨(hkS _ (.inl (.inl ⟨l, ⟨hli, hl⟩, rfl⟩))).trans (hgM l ⟨hli, hl⟩).1,
        (hkS _ (.inl (.inr ⟨l, ⟨hli, hl⟩, rfl⟩))).trans (hgM l ⟨hli, hl⟩).2⟩
  have hsigns : ∀ m, χ (p m) = p m ∨ χ (p m) = -p m := fun m =>
    (hgp m).imp (hkS _ (.inr ⟨m, rfl⟩)).trans (hkS _ (.inr ⟨m, rfl⟩)).trans
  refine ⟨k * g, mul_mem hk hg, hother, hsigns, ?_⟩
  have hform : ∀ x, (∀ l, l ≠ j → B x (e l) = 0 ∧ B x (f l) = 0) → (∀ m, B x (p m) = 0) →
      B (χ x) (f j) • e j + B (χ x) (e j) • f j = χ x := by
    intro x hx hxp
    rw [← sub_eq_zero]
    refine h.complete _ (fun l => ?_) (fun l => ?_) fun m => ?_
    · rcases eq_or_ne l j with rfl | hlj
      · simp [hp.left, hp.pair' hB]
      · have := hiso x (e l)
        rw [(hother l hlj).1, (hx l hlj).1] at this
        simp [hp.left, hp.orth' hB hlj, this]
    · rcases eq_or_ne l j with rfl | hlj
      · simp [hp.right, hp.pair]
      · have := hiso x (f l)
        rw [(hother l hlj).2, (hx l hlj).2] at this
        simp [hp.right, hp.orth j l hlj.symm, this]
    · have h0 : B (χ x) (p m) = 0 := by
        have := hiso x (p m)
        rw [hxp] at this
        rcases hsigns m with a | a <;> simpa [a] using this
      simp [(h.mixed j m).1, (h.mixed j m).2, h0]
  have hE := hform (e j) (fun l hl => ⟨hp.left _ _, hp.orth j l hl.symm⟩) fun m => (h.mixed j m).1
  have hF := hform (f j) (fun l hl => ⟨hp.orth' hB hl, hp.right _ _⟩) fun m => (h.mixed j m).2
  set a := B (χ (e j)) (f j)
  set b := B (χ (e j)) (e j)
  set c := B (χ (f j)) (e j)
  set d := B (χ (f j)) (f j)
  have hee := hiso (e j) (e j)
  have hff := hiso (f j) (f j)
  have hef := hiso (e j) (f j)
  rw [← hE] at hee hef
  rw [← hF] at hff hef
  simp [hp.left, hp.right, hp.pair, hp.pair' hB] at hee hff hef
  change χ (e j) = e j ∧ χ (f j) = f j ∨ χ (e j) = -e j ∧ χ (f j) = -f j ∨
    χ (e j) = f j ∧ χ (f j) = e j ∨ χ (e j) = -f j ∧ χ (f j) = -e j
  rw [← hE, ← hF]
  rcases (show a = 0 ∨ b = 0 by rcases mul_eq_zero.1 (show a * b = 0 by linarith) with h | h <;>
    simp [h]) with ha | hb
  · have hbd : b * d = 1 := by rw [ha] at hef; linarith
    rcases Int.isUnit_iff.1 (.of_mul_eq_one _ hbd) with hb | hb <;> rw [hb] at hbd <;>
      (have hc : c = 0 := by
        rcases mul_eq_zero.1 (show c * d = 0 by linarith) with h | h <;> [exact h; omega])
    · simp [ha, hb, hc, show d = 1 by linarith]
    · simp [ha, hb, hc, show d = -1 by linarith]
  · have hac : a * c = 1 := by rw [hb] at hef; linarith
    rcases Int.isUnit_iff.1 (.of_mul_eq_one _ hac) with ha | ha <;> rw [ha] at hac <;>
      (have hd : d = 0 := by
        rcases mul_eq_zero.1 (show c * d = 0 by linarith) with h | h <;> [omega; exact h])
    · simp [ha, hb, hd, show c = 1 by linarith]
    · simp [ha, hb, hd, show c = -1 by linarith]

end TopologicalFour
