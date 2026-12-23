import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelKoszul

/-!
# Koszul homology from its pieces

Let a graded module with operators of degree two be given, and for each degree a family of modules
for the subsets of a finite set, with a differential. Let these be the pieces of the Koszul complex
of the operators. Then the homology of the families for all degrees is the Koszul homology.

## Main definitions

* `WebsterWilliamson.pieceClasses`: the pairs with components in given modules.

## Main results

* `WebsterWilliamson.isKoszulHomology_pieceClasses`: the Koszul homology from the families.
-/

noncomputable section

namespace WebsterWilliamson

variable {R : Type*} [CommRing R] {N : ℕ} {Y X : Type*} [AddCommGroup Y] [Module R Y]
  [AddCommGroup X] [Module R X] {θ : Fin N → Module.End R Y} {P : ℤ → Submodule R Y}
  {Q : ℤ → Submodule R X} {l : ℕ} {ι : Type*} {g : ι → ℤ} {W : ι → Finset (Fin N) → Type*}
  [∀ n B, AddCommGroup (W n B)] [∀ n B, Module R (W n B)] {Z : ι → Type*}
  [∀ n, AddCommGroup (Z n)] [∀ n, Module R (Z n)]

/-- The pairs whose components belong to given modules. -/
def pieceClasses (τ : ∀ n B, Y →ₗ[R] W n B) (σ : ∀ n, X →ₗ[R] Z n)
    (D : ∀ n, Submodule R ((∀ B, W n B) × Z n)) : Submodule R ((Finset (Fin N) → Y) × X) :=
  ⨅ n, (D n).comap ((LinearMap.pi fun B ↦ τ n B ∘ₗ LinearMap.proj B).prodMap (σ n))

variable {τ : ∀ n B, Y →ₗ[R] W n B} {σ : ∀ n, X →ₗ[R] Z n}
  {D : ∀ n, Submodule R ((∀ B, W n B) × Z n)}

theorem mem_pieceClasses {x : Finset (Fin N) → Y} {y : X} :
    (x, y) ∈ pieceClasses τ σ D ↔ ∀ n, (fun B ↦ τ n B (x B), σ n y) ∈ D n := by
  simp only [pieceClasses, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

variable {δ : ∀ n, Module.End R (∀ B, W n B)} (hg : Function.Injective g)
  (hθ : ∀ s p, ∀ y ∈ P p, θ s y ∈ P (p + 2))
  (hδ : ∀ n v B, (∀ s ∉ B, v (insert s B) = 0) → δ n v B = 0)
  (hτδ : ∀ n x, δ n (fun B ↦ τ n B (x B)) = fun B ↦ τ n B (koszulMap θ x B))
  (hτ : ∀ n B, Set.BijOn (τ n B) (P (g n - 2 * B.card)) Set.univ)
  (hτ₀ : ∀ n B p, ∀ y ∈ P p, p ≠ g n - 2 * B.card → τ n B y = 0)
  (hP : ∀ p, (∀ n, g n ≠ p) → P (p - 2 * l) = ⊥)
  (hσ₀ : ∀ n p, ∀ y ∈ Q p, p ≠ g n → σ n y = 0) (hσ : ∀ y, (∀ n, σ n y = 0) → y = 0)
  (h₁ : ∀ n v z, (v, z) ∈ D n → (∀ B : Finset (Fin N), B.card = l → v B = 0) → z = 0)
  (h₂ : ∀ n v, (∀ B : Finset (Fin N), B.card + 1 = l → δ n v B = 0) →
    ∃ y ∈ Q (g n), (v, σ n y) ∈ D n)
  (h₃ : ∀ n, ∀ y ∈ Q (g n), ∃ v, (∀ B : Finset (Fin N), B.card + 1 = l → δ n v B = 0) ∧
    (v, σ n y) ∈ D n)
  (h₄ : ∀ n v, (∀ B : Finset (Fin N), B.card + 1 = l → δ n v B = 0) → ((v, 0) ∈ D n ↔
    ∃ w, ∀ B : Finset (Fin N), B.card = l → δ n w B = v B))

include hg hθ hδ hτδ hτ hτ₀ hP hσ₀ hσ h₁ h₂ h₃ h₄ in
/-- **Koszul homology from its pieces.** -/
theorem isKoszulHomology_pieceClasses : IsKoszulHomology θ P Q l (pieceClasses τ σ D) := by
  classical
  have hD₀ (n v) (hv : ∀ B : Finset (Fin N), B.card = l → v B = 0) : (v, 0) ∈ D n := by
    refine (h₄ n v fun B hB ↦ hδ n v B fun s hs ↦ hv _ ?_).2 ⟨0, fun B hB ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hs, hB]
    · rw [map_zero, hv B hB]
      rfl
  have hD {n v v' z} (hv : ∀ B : Finset (Fin N), B.card = l → v B = v' B) (h : (v, z) ∈ D n) :
      (v', z) ∈ D n := by
    have := add_mem h (hD₀ n (v' - v) fun B hB ↦ by rw [Pi.sub_apply, hv B hB, sub_self])
    rwa [Prod.mk_add_mk, add_sub_cancel, add_zero] at this
  have hδ' {n v v' B} (h : ∀ s ∉ B, v (insert s B) = v' (insert s B)) : δ n v B = δ n v' B := by
    rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    exact hδ n _ B fun s hs ↦ sub_eq_zero.2 (h s hs)
  have hcard {s : Fin N} {B : Finset (Fin N)} (hs : s ∉ B) {m : ℕ} (hB : B.card + 1 = m) :
      (insert s B).card = m := (Finset.card_insert_of_notMem hs).trans hB
  -- families come from chains
  have lift (n) (m : ℕ) (v : ∀ B, W n B) : ∃ x ∈ koszulChains P m (g n),
      ∀ B : Finset (Fin N), B.card = m → τ n B (x B) = v B := by
    choose x hx hx' using fun B ↦ (hτ n B).2.2 (Set.mem_univ (v B))
    refine ⟨fun B ↦ if B.card = m then x B else 0, mem_koszulChains.2 fun B ↦
      ⟨fun hB ↦ ?_, fun hB ↦ if_neg (mt (congrArg _) hB)⟩, fun B hB ↦ ?_⟩
    · rw [if_pos (Nat.cast_inj.1 hB), ← hB]
      exact hx B
    · exact (congrArg (τ n B) (if_pos hB)).trans (hx' B)
  have hk {m : ℕ} {p} {x : Finset (Fin N) → Y} (hx : x ∈ koszulChains P m p) (B : Finset (Fin N)) :
      (B.card + 1 = m → koszulMap θ x B ∈ P (p - 2 * B.card)) ∧
        (B.card + 1 ≠ m → koszulMap θ x B = 0) := by
    rw [koszulMap_apply]
    refine ⟨fun hB ↦ sum_mem fun s hs ↦ zsmul_mem ?_ _, fun hB ↦ Finset.sum_eq_zero fun s hs ↦ ?_⟩
    · have := hθ s _ _ ((mem_koszulChains.1 hx (insert s B)).1
        (congrArg _ (hcard (Finset.mem_compl.1 hs) hB)))
      rwa [← hB, Nat.cast_add, Nat.cast_one, mul_add, mul_one, sub_add_eq_sub_sub,
        sub_add_cancel] at this
    · rw [(mem_koszulChains.1 hx (insert s B)).2 fun h ↦ hB ((hcard
        (Finset.mem_compl.1 hs) rfl).symm.trans (Nat.cast_inj.1 h)), map_zero, smul_zero]
  -- the other components of a homogeneous chain
  have hn {n n'} {x : Finset (Fin N) → Y} (hx : x ∈ koszulChains P l (g n)) (hn : n' ≠ n)
      (B : Finset (Fin N)) : τ n' B (x B) = 0 := by
    by_cases hB : (B.card : ℤ) = l
    · refine hτ₀ n' B _ _ ((mem_koszulChains.1 hx B).1 hB) fun h ↦ hn (hg ?_)
      rw [hB] at h
      exact (sub_left_injective h).symm
    · rw [(mem_koszulChains.1 hx B).2 hB, map_zero]
  have hmem {n} {x : Finset (Fin N) → Y} (hx : x ∈ koszulChains P l (g n)) {y} (hy : y ∈ Q (g n)) :
      (x, y) ∈ pieceClasses τ σ D ↔ (fun B ↦ τ n B (x B), σ n y) ∈ D n := by
    refine mem_pieceClasses.trans ⟨fun h ↦ h n, fun h n' ↦ ?_⟩
    obtain rfl | h' := eq_or_ne n' n
    · exact h
    · rw [hσ₀ n' _ y hy (hg.ne h'.symm)]
      exact hD₀ n' _ fun B _ ↦ hn hx h' B
  have hcyc {n} {x : Finset (Fin N) → Y} (hx : x ∈ koszulCycles θ P l (g n)) :
      δ n (fun B ↦ τ n B (x B)) = 0 := by
    rw [hτδ, LinearMap.mem_ker.1 hx.2]
    exact funext fun B ↦ map_zero _
  have hP' {p : ℤ} (hp : ∀ n, g n ≠ p) :
      (∀ x ∈ koszulChains (N := N) P l p, x = 0) ∧ ∀ y ∈ Q p, y = 0 := by
    refine ⟨fun x hx ↦ funext fun B ↦ ?_, fun y hy ↦ hσ y fun n ↦ hσ₀ n p y hy (hp n).symm⟩
    by_cases hB : (B.card : ℤ) = l
    · have := (mem_koszulChains.1 hx B).1 hB
      rwa [hP p hp] at this
    · exact (mem_koszulChains.1 hx B).2 hB
  refine ⟨fun y hy ↦ hσ y fun n ↦ ?_, fun p x hx ↦ ?_, fun p y hy ↦ ?_, fun p x hx ↦ ?_⟩
  · exact h₁ n _ _ (mem_pieceClasses.1 hy n) fun B _ ↦ map_zero _
  · by_cases h : ∃ n, g n = p
    · obtain ⟨n, rfl⟩ := h
      obtain ⟨y, hy, h⟩ := h₂ n (fun B ↦ τ n B (x B)) fun B _ ↦ congrFun (hcyc hx) B
      exact ⟨y, hy, (hmem hx.1 hy).2 h⟩
    · obtain rfl := (hP' (not_exists.1 h)).1 x hx.1
      exact ⟨0, zero_mem _, zero_mem _⟩
  · by_cases h : ∃ n, g n = p
    · obtain ⟨n, rfl⟩ := h
      obtain ⟨v, hv, h⟩ := h₃ n y hy
      obtain ⟨x, hx, hxv⟩ := lift n l v
      refine ⟨x, ⟨hx, LinearMap.mem_ker.2 (funext fun B ↦ ?_)⟩,
        (hmem hx hy).2 (hD (fun B hB ↦ (hxv B hB).symm) h)⟩
      by_cases hB : B.card + 1 = l
      · refine (hτ n B).2.1 ((hk hx B).1 hB) (zero_mem _) ?_
        refine (congrFun (hτδ n x) B).symm.trans (.trans ?_ (map_zero _).symm)
        exact (hδ' fun s hs ↦ hxv _ (hcard hs hB)).trans (hv B hB)
      · exact (hk hx B).2 hB
    · obtain rfl := (hP' (not_exists.1 h)).2 y hy
      exact ⟨0, zero_mem _, zero_mem _⟩
  · by_cases h : ∃ n, g n = p
    · obtain ⟨n, rfl⟩ := h
      rw [hmem hx.1 (zero_mem _), map_zero, h₄ n _ fun B _ ↦ congrFun (hcyc hx) B]
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
      · obtain ⟨z, hz, hzw⟩ := lift n (l + 1) w
        refine ⟨z, by exact_mod_cast hz, funext fun B ↦ ?_⟩
        by_cases hB : B.card = l
        · refine (hτ n B).2.1 ((hk hz B).1 (congrArg (· + 1) hB)) ?_ ?_
          · rw [hB]
            exact (mem_koszulChains.1 hx.1 B).1 (congrArg _ hB)
          · refine (congrFun (hτδ n z) B).symm.trans (.trans ?_ (hw B hB))
            exact hδ' fun s hs ↦ hzw _ (hcard hs (congrArg (· + 1) hB))
        · rw [(hk hz B).2 fun h ↦ hB (Nat.succ_injective h),
            (mem_koszulChains.1 hx.1 B).2 (mt Nat.cast_inj.1 hB)]
      · refine ⟨fun B ↦ τ n B (z B), fun B _ ↦ ?_⟩
        rw [hτδ, hzx]
    · obtain rfl := (hP' (not_exists.1 h)).1 x hx.1
      exact iff_of_true (zero_mem _) (zero_mem _)

end WebsterWilliamson
