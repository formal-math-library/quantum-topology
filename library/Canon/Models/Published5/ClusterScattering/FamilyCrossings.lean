import Canon.Models.Published5.ClusterScattering.Perturbation
import Canon.Published5.ClusterScattering.ConsistentFamily
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Weight

open Filter Topology Cluster

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- A primitive element of `N⁺` is determined by its hyperplane. -/
theorem eq_of_wallHyperplane_eq {n n' : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hn' : Finset.univ.gcd n' = 1) (h : wallHyperplane n = wallHyperplane n') : n = n' := by
  classical
  have hval : ∀ (m : ex →₀ ℕ) (i j : ex) (a b : ℝ),
      intPairing (wallNormal m) (a • Pi.single (i : ι) 1 + b • Pi.single (j : ι) 1) =
        a * m i + b * m j := by
    intro m i j a b
    have h1 : ∀ l : ex, intPairing (wallNormal m) (Pi.single (l : ι) 1) = m l := by
      intro l
      simp [intPairing, dotProduct_single, wallNormal]
    rw [intPairing_add_right, intPairing_smul_right, intPairing_smul_right, h1, h1]
  have hcross : ∀ i j : ex, n j * n' i = n i * n' j := by
    intro i j
    have h1 : (n j : ℝ) • Pi.single (i : ι) (1 : ℝ) + (-(n i : ℝ)) • Pi.single (j : ι) (1 : ℝ) ∈
        wallHyperplane n := by
      change intPairing _ _ = 0
      rw [hval]
      ring
    rw [h] at h1
    change intPairing _ _ = 0 at h1
    rw [hval] at h1
    have h2 : (n j : ℝ) * n' i = n i * n' j := by linarith
    exact_mod_cast h2
  ext i
  have h1 : Finset.univ.gcd (fun j => n j * n' i) = n' i := by
    rw [Finset.gcd_mul_right, hn, one_mul, normalize_eq]
  have h2 : Finset.univ.gcd (fun j => n i * n' j) = n i := by
    rw [Finset.gcd_mul_left, hn', mul_one, normalize_eq]
  rw [← h1, ← h2]
  exact congrArg _ (funext fun j => (hcross i j).symm)

/-- A general point lies on the hyperplane of at most one primitive element of `N⁺`. -/
theorem IsGeneral.eq_of_mem {x : ι → ℝ} (hx : IsGeneral x) {n n' : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) (hn' : Finset.univ.gcd n' = 1) (h : x ∈ wallHyperplane n)
    (h' : x ∈ wallHyperplane n') : n = n' := by
  have hne : ∀ m : ex →₀ ℕ, Finset.univ.gcd m = 1 → m ≠ 0 := fun m hm h0 =>
    one_ne_zero (hm.symm.trans (Finset.gcd_eq_zero_iff.2 fun j _ => DFunLike.congr_fun h0 j))
  exact eq_of_wallHyperplane_eq hn hn' (isGeneral_iff.1 hx _ _ (wallNormal_ne_zero (hne n hn))
    (wallNormal_ne_zero (hne n' hn')) h h')

/-- A finite set can be listed in the order of a function to the real numbers. -/
theorem exists_list_pairwise_le {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℝ) :
    ∃ l : List α, l.Nodup ∧ l.Pairwise (fun a b => f a ≤ f b) ∧ ∀ a, a ∈ l ↔ a ∈ S := by
  classical
  lift S to Finset α using hS
  induction S using Finset.induction_on_max_value f with
  | empty => exact ⟨[], List.nodup_nil, List.Pairwise.nil, by simp⟩
  | insert a s ha hle ih =>
    obtain ⟨l, hnd, hl, hmem⟩ := ih
    have hmem' : ∀ x ∈ l, x ∈ s := fun x hx => by simpa using (hmem x).1 hx
    refine ⟨l ++ [a], List.nodup_append.2 ⟨hnd, List.nodup_singleton a, fun x hx y hy => ?_⟩,
      List.pairwise_append.2 ⟨hl, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩,
      fun x => by simp [hmem, or_comm]⟩ <;> rw [List.mem_singleton.1 hy]
    · rintro rfl
      exact ha (hmem' x hx)
    · exact hle x (hmem' x hx)

/-- A finite set can be listed in the strict order of an injective function to the real numbers. -/
theorem exists_list_pairwise_lt {α : Type*} {S : Set α} (hS : S.Finite) {f : α → ℝ}
    (hf : Set.InjOn f S) :
    ∃ l : List α, l.Pairwise (fun a b => f a < f b) ∧ ∀ a, a ∈ l ↔ a ∈ S := by
  obtain ⟨l, hnd, hl, hmem⟩ := exists_list_pairwise_le hS f
  exact ⟨l, (hnd.and hl).imp_of_mem fun ha hb h => h.2.lt_of_ne fun he =>
    h.1 (hf ((hmem _).1 ha) ((hmem _).1 hb) he), hmem⟩

variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- At a given time, a path through general points crosses at most one wall of a family. -/
theorem injOn_fst_crossings {γ : ℝ → ι → ℝ} (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsGeneral (γ t))
    (F : WallFamily B k) (N : ℕ) :
    Set.InjOn Prod.fst {a : ℝ × Wall B k | 0 < a.1 ∧ a.1 < 1 ∧
      ∃ n hn, n.degree ≤ N ∧ γ a.1 ∈ wallHyperplane n ∧ a.2 = F.wall n hn (γ a.1)} := by
  rintro ⟨t, W⟩ ⟨h0, h1, n, hn, -, hmem, hW⟩ ⟨_, W'⟩ ⟨-, -, n', hn', -, hmem', hW'⟩ rfl
  obtain rfl := (hγ t ⟨h0.le, h1.le⟩).eq_of_mem hn hn' hmem hmem'
  exact Prod.ext rfl (hW.trans hW'.symm)

/-- Along a generic path, a family of wall functions is crossed finitely often to each order. -/
theorem IsGenericPath.exists_isCrossingList {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath (rationalHyperplanes ι) γ) (F : WallFamily B k) (N : ℕ) :
    ∃ l, F.IsCrossingList γ N l := by
  have hinj := injOn_fst_crossings hγ.isGeneral F N
  refine exists_list_pairwise_lt (Set.Finite.of_finite_image ?_ hinj) hinj
  have hfin : (⋃ n ∈ {n : ex →₀ ℕ | n.degree ≤ N}, {t ∈ Set.Icc (0 : ℝ) 1 |
      wallNormal n ≠ 0 ∧ intPairing (wallNormal n) (γ t) = 0}).Finite := by
    refine (Finsupp.finite_of_degree_le N).biUnion fun n _ => ?_
    by_cases hn : wallNormal n = 0
    · simp [hn]
    · exact (hγ.finite_setOf hn).subset fun t ht => ⟨ht.1, ht.2.2⟩
  refine hfin.subset ?_
  rintro _ ⟨⟨t, W⟩, ⟨h0, h1, n, hn, hN, hmem, hW⟩, rfl⟩
  refine Set.mem_biUnion (x := n) hN ⟨⟨h0.le, h1.le⟩, wallNormal_ne_zero fun h => ?_, hmem⟩
  exact one_ne_zero (hn.symm.trans (Finset.gcd_eq_zero_iff.2 fun j _ => DFunLike.congr_fun h j))

/-- The crossing list of a family along a path is unique. -/
theorem WallFamily.IsCrossingList.unique {F : WallFamily B k}
    {γ : ℝ → ι → ℝ} {N : ℕ} {l l' : List (ℝ × Wall B k)} (h : F.IsCrossingList γ N l)
    (h' : F.IsCrossingList γ N l') : l = l' := by
  have hnd : ∀ {l : List (ℝ × Wall B k)}, F.IsCrossingList γ N l → l.Nodup := fun h =>
    h.1.imp fun hab he => (he ▸ hab).false
  refine ((List.perm_ext_iff_of_nodup (hnd h) (hnd h')).2 fun a =>
    (h.2 a).trans (h'.2 a).symm).eq_of_pairwise (fun a b _ _ hab hba => ?_) h.1 h'.1
  exact absurd hab hba.not_gt

/-- Two families with the same functions at the general points have the same crossings along generic
paths. -/
theorem WallFamily.IsCrossingList.congr {F F' : WallFamily B k} {γ : ℝ → ι → ℝ} {N : ℕ}
    {l : List (ℝ × Wall B k)} (hl : F.IsCrossingList γ N l)
    (h : ∀ (n : ex →₀ ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 → IsGeneral x → x ∈ wallHyperplane n →
      F.series n x = F'.series n x)
    (hγ : IsGenericPath (rationalHyperplanes ι) γ) : F'.IsCrossingList γ N l := by
  have hW : ∀ (n : ex →₀ ℕ) (hn : Finset.univ.gcd n = 1) (t : ℝ), 0 < t → t < 1 →
      γ t ∈ wallHyperplane n → F.wall n hn (γ t) = F'.wall n hn (γ t) := fun n hn t h0 h1 hx => by
    unfold WallFamily.wall
    congr 1
    exact h n _ hn (hγ.isGeneral _ ⟨h0.le, h1.le⟩) hx
  refine ⟨hl.1, fun a => (hl.2 a).trans (and_congr_right fun h0 => and_congr_right fun h1 =>
    exists_congr fun n => exists_congr fun hn => and_congr_right fun _ =>
      and_congr_right fun hx => ?_)⟩
  rw [hW n hn a.1 h0 h1 hx]

end Published5.Scattering
