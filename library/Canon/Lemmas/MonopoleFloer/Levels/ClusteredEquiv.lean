/-
Clusters that belong to a Heegaard diagram, by equivalences with other complexes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterAction
import Canon.Lemmas.MonopoleFloer.Levels.ClusteredPlusPart

/-!
# Clusters and equivalences with other complexes

For each generator `x` of a Heegaard diagram let a complex with clusters be equivalent to another
one that has a single generator for each label `(x, n)` of bounded action. Then the counts between
these generators show that the complex is close to one that contains a part of the plus complex of
the diagram.

## Main result

* `MonopoleFloer.LevelComplex.IsClustered.exists_isPlusPart_of_isShiftMap`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

/-- **A clustered complex is close to one that contains a part of the plus complex**, if for each
`x` it is equivalent to a complex with a single generator `s x n` of the label `(x, n)`, if the
differential is that of the plus complex between these generators, and if the equivalence takes the
action, up to a homotopy, to a shift map that leads from `s x (n + 1)` to `s x n`. -/
theorem IsClustered.exists_isPlusPart_of_isShiftMap {N : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [Fact (∀ u : Rˣ, u * u = 1)] {G : Type} [Finite G] {A : G → ℝ} {c : G → G → ℤ → R}
    {d : G × ℕ → ZMod N} {S : Set ℤ} {a η : ℝ} {K : LevelComplex N R}
    {lab : K.Generator → G × ℕ} {deg : K.Generator → ℤ}
    (hK : IsClustered (fun m : G × ℕ => A m.1 + m.2) d S (a + 1) η K lab deg) (hη : 0 ≤ η)
    (hd : ∀ x n, d (x, n + 1) = d (x, n) + 2)
    (hKU : IsFilteredMap (fun m : G × ℕ => A m.1 + m.2) (a + 1) lab lab K.action)
    {B : G → Type} {lab' : ∀ x, B x → G × ℕ} {deg' : ∀ x, B x → ℤ}
    {δ' U : ∀ x, Module.End R (B x →₀ R)} (hδ' : ∀ x, IsClusterMap
      (fun m : G × ℕ => A m.1 + m.2) (a + 1) (lab' x) (deg' x) (lab' x) (deg' x) (-1) (δ' x))
    {F P' : ∀ x, (B x →₀ R) →ₗ[R] (K.Generator →₀ R)}
    {P F' : ∀ x, (K.Generator →₀ R) →ₗ[R] (B x →₀ R)}
    (hF : ∀ x, IsClusterEquiv (fun m : G × ℕ => A m.1 + m.2) (a + 1) (lab' x) (deg' x) lab deg
      (δ' x) K.differential (F x) (F' x))
    (hP : ∀ x, IsClusterEquiv (fun m : G × ℕ => A m.1 + m.2) (a + 1) lab deg (lab' x) (deg' x)
      K.differential (δ' x) (P x) (P' x)) {s : ∀ x, ℕ → B x}
    (hs : ∀ (x : G) (k : ℕ), A x + k ≤ a + 1 → lab' x (s x k) = (x, k) ∧ deg' x (s x k) = 0 ∧
      ∀ g, lab' x g = (x, k) → g = s x k) {σ : ZMod N → Rˣ} (hσ : Function.Periodic σ 2)
    {ε : G × ℕ → Rˣ}
    (hc : ∀ l m : G × ℕ, A l.1 + l.2 ≤ a + 1 → A m.1 + m.2 ≤ a + 1 →
      P m.1 (F m.1 (single (s m.1 m.2) 1)) (s m.1 m.2) *
        P m.1 (K.differential (F l.1 (single (s l.1 l.2) 1))) (s m.1 m.2) =
          σ (d l) * ε l * ε m * c l.1 m.1 (l.2 - m.2))
    (hU : ∀ x, IsShiftMap A (a + 1) (lab' x) (deg' x) (U x) ∧
      (∀ n : ℕ, A x + n ≤ a → U x (single (s x (n + 1)) 1) (s x n) = ε (x, n + 1) * ε (x, n)) ∧
      ∃ Z, IsFilteredMap (fun m : G × ℕ => A m.1 + m.2) (a + 1) (lab' x) lab Z ∧
        ∀ g, A (lab' x g).1 + (lab' x g).2 ≤ a + 1 →
          K.action (F x (single g 1)) - F x (U x (single g 1)) =
            K.differential (Z (single g 1)) + Z (δ' x (single g 1)))
    (ha : ∃ x, A x ≤ a) :
    ∃ K', (∀ q, IsClose S q η K K') ∧ ∃ w, IsPlusPart A c d S a η (K'.twist hσ) w ε := by
  -- the contractions of the clusters
  have hw (l : G × ℕ) (hl : A l.1 + l.2 ≤ a + 1) :=
    (hF l.1).exists_isClusterContraction hK.isClusterMap (hδ' l.1) (hP l.1) (s := s l.1 l.2)
      (by rw [(hs _ _ hl).1]; exact hl) (hs _ _ hl).2.1
      (by rw [(hs _ _ hl).1]; exact (hs _ _ hl).2.2)
  choose! u h hu hc' using hw
  let i (l : G × ℕ) : K.Generator →₀ R := innerPart (lab' l.1) lab (F l.1) (single (s l.1 l.2) 1)
  let p (l : G × ℕ) : (K.Generator →₀ R) →ₗ[R] R :=
    u l • lapply (s l.1 l.2) ∘ₗ innerPart lab (lab' l.1) (P l.1)
  have hip (l : G × ℕ) (hl : A l.1 + l.2 ≤ a + 1) :
      IsClusterContraction lab deg K.differential l (i l) (p l) (h l) := by
    have h1 := hc' l hl
    rwa [(hs _ _ hl).1] at h1
  choose hU hUx Z hZ hUZ using hU
  choose H hH hFF using fun x => (hF x).exists_homotopy_inverse
  refine hK.exists_isPlusPart hη hip hσ (fun l m hl hm => ?_) hd
    (V := fun x => F x ∘ₗ U x ∘ₗ F' x) (W := fun x => Z x ∘ₗ F' x - K.action ∘ₗ H x)
    (fun x g hg => ?_)
    (fun x => (hU x).comp (hF x).isClusterMap (hF x).isClusterMap_inverse) (fun x n hx => ?_)
    (fun x => ((hF x).isClusterMap_inverse.isFilteredMap.comp (hZ x)).sub
      ((hH x).isFilteredMap.comp hKU)) ha
  · have h1 := hu m hm
    have h2 : u m = P m.1 (F m.1 (single (s m.1 m.2) 1)) (s m.1 m.2) :=
      left_inv_eq_right_inv (sign_mul_self (Units.mkOfMulEqOne _ _ h1)) h1
    have h3 : p m (K.differential (i l)) =
        P m.1 (F m.1 (single (s m.1 m.2) 1)) (s m.1 m.2) *
          P m.1 (K.differential (F l.1 (single (s l.1 l.2) 1))) (s m.1 m.2) := by
      obtain ⟨h3, h4, h5⟩ := hs l.1 l.2 hl
      obtain ⟨h6, h7, h8⟩ := hs m.1 m.2 hm
      rw [← h2]
      exact congrArg (u m * ·) (innerPart_differential_innerPart_apply hK.isClusterMap (hδ' l.1)
        (hδ' m.1) (hF l.1).isClusterMap (hF l.1).comp_differential (hP m.1).isClusterMap
        (hP m.1).comp_differential (h3 ▸ hl) h4 (h3 ▸ h5) h7 (h6 ▸ h8))
    rw [h3, hc l m hl hm, mul_assoc (σ (d l) : R), mul_assoc (σ (d l) : R), ← mul_assoc,
      sign_mul_self, one_mul]
  · have h1 := (hF x).isClusterMap_inverse.isFilteredMap.congr
      (X := K.action ∘ₗ F x - F x ∘ₗ U x) (Y := K.differential ∘ₗ Z x + Z x ∘ₗ δ' x) (hUZ x) hg
    have h2 := congrArg K.action (hFF x g hg)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      K.action_differential] at h1 h2 ⊢
    rw [(hF x).inverse_comp_differential g hg,
      ← sub_sub_sub_cancel_left _ _ (K.action (F x (F' x (single g 1)))), h1, h2]
    abel
  · have hx' : A x + n ≤ a + 1 := by linarith
    have hx'' : A x + (n + 1 : ℕ) ≤ a + 1 := by push_cast; linarith
    obtain ⟨h1, h2, h3⟩ := hs x n hx'
    obtain ⟨h4, h5, h6⟩ := hs x (n + 1) hx''
    refine (hF x).functional_apply (hδ' x)
      (fun v hv => map_mem_supported (fun g hg g' hg' => ?_) hv) (h4 ▸ hx'') h5 (h4 ▸ h6)
      (h1 ▸ hx') h2 (fun g hg => ?_) (hip (x, n) hx')
    · obtain ⟨h7, h8⟩ := (hU x).lt_and_le hg.1 (mem_support_iff.1 hg')
      exact ⟨h7.le.trans hg.1, hg.2.trans h8⟩
    · have hg := mem_support_iff.1 hg
      rw [sub_apply, smul_apply] at hg
      obtain rfl | h7 := eq_or_ne g (s x n)
      · rw [single_eq_same, hUx x n hx, smul_eq_mul, mul_one, sub_self] at hg
        exact absurd rfl hg
      · rw [single_eq_of_ne h7, smul_zero, sub_zero] at hg
        obtain ⟨h8, -⟩ | ⟨h8, h9⟩ := hU x _ (h4 ▸ hx'') g hg
        · rw [h4, Prod.mk.injEq, add_left_inj] at h8
          exact absurd (h3 g (Prod.ext h8.1.symm h8.2.symm)) h7
        · exact ⟨h8.le.trans (h4 ▸ hx''), by omega⟩

end MonopoleFloer.LevelComplex
