import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.KoszulQuotient
import Canon.Lemmas.Soergel.KoszulReindex

/-!
# Exterior multiplication and contraction on Koszul chains

For a family `θ` of endomorphisms of a module `V`, indexed by `Fin n`, the Koszul differential
`Soergel.koszulDiff θ` is the contraction with `θ` on the families of elements of `V` indexed by
the subsets of `Fin n`. This file adds the exterior multiplication `Soergel.koszulWedge π` by a
second family and proves the relations between the two: each squares to zero when its family
commutes, and for two families that commute with each other the anticommutator of the
contraction with `θ` and the exterior multiplication by `π` is the operator `∑ i, θ i ∘ π i`,
applied to every member of a family.

## Main results

* `Soergel.koszulWedge`: exterior multiplication by a family of endomorphisms.
* `Soergel.koszulWedge_koszulWedge`: it squares to zero for a commuting family.
* `Soergel.koszulDiff_koszulWedge_add`: the anticommutator of contraction and exterior
  multiplication.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Exterior multiplication by a family `π` of endomorphisms of `V` on the families of elements
of `V` indexed by the sets of indices: the value of the product at a set `I` is the sum over
`i ∈ I` of `± π i (f (I \ {i}))`, with the sign `koszulSign I i`. -/
def koszulWedge (π : Fin n → V →ₗ[k] V) : (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun I => ∑ i ∈ I, koszulSign I i • (π i ∘ₗ LinearMap.proj (I.erase i))

/-- The value of an exterior product at a set of indices. -/
theorem koszulWedge_apply (π : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V)
    (I : Finset (Fin n)) :
    koszulWedge π f I = ∑ i ∈ I, koszulSign I i • π i (f (I.erase i)) := by
  simp [koszulWedge]

/-- The sign of an index in a set does not change when the index itself is added. -/
theorem koszulSign_insert_self (J : Finset (Fin n)) (i : Fin n) :
    koszulSign (insert i J) i = koszulSign J i := by
  rw [koszulSign, koszulSign, Finset.filter_insert, if_neg (lt_irrefl i)]

/-- The contraction at a set of indices, with the signs written by `koszulSign`. -/
theorem koszulDiff_apply' (θ : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V)
    (J : Finset (Fin n)) :
    koszulDiff θ f J = ∑ i ∈ Jᶜ, koszulSign J i • θ i (f (insert i J)) := by
  rw [koszulDiff_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← koszulSign_insert_self J i]
  rfl

/-- The square of a Koszul sign is one. -/
theorem koszulSign_mul_self (J : Finset (Fin n)) (i : Fin n) :
    koszulSign J i * koszulSign J i = 1 := by
  rw [koszulSign, ← mul_pow]
  simp

/-- Adding a smaller index to a set changes the Koszul sign. -/
theorem koszulSign_insert_of_lt {J : Finset (Fin n)} {r i : Fin n} (hr : r ∉ J) (h : r < i) :
    koszulSign (insert r J) i = -koszulSign J i := by
  have h1 := koszulSign_erase_of_lt (I := insert r J) (Finset.mem_insert_self r J) h
  rw [Finset.erase_insert hr] at h1
  rw [h1, neg_neg]

/-- Adding an index that is not smaller does not change the Koszul sign. -/
theorem koszulSign_insert_of_le {J : Finset (Fin n)} {r i : Fin n} (hr : r ∉ J) (h : i ≤ r) :
    koszulSign (insert r J) i = koszulSign J i := by
  have h1 := koszulSign_erase_of_le (I := insert r J) h
  rw [Finset.erase_insert hr] at h1
  exact h1.symm

/-- The signs of adding an index `r` and removing an index `i` in the two possible orders are
opposite. -/
theorem koszulSign_insert_mul_erase {J : Finset (Fin n)} {r i : Fin n} (hr : r ∉ J)
    (hi : i ∈ J) :
    koszulSign J r * koszulSign (insert r J) i = -(koszulSign J i * koszulSign (J.erase i) r) := by
  have hne : r ≠ i := fun h => hr (h ▸ hi)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [koszulSign_insert_of_lt hr h, koszulSign_erase_of_le (le_of_lt h)]
    ring
  · rw [koszulSign_insert_of_le hr (le_of_lt h), koszulSign_erase_of_lt hi h]
    ring

/-- Exterior multiplication by a commuting family of endomorphisms squares to zero. -/
theorem koszulWedge_koszulWedge (π : Fin n → V →ₗ[k] V) (hπ : ∀ i j, π i ∘ₗ π j = π j ∘ₗ π i)
    (f : Finset (Fin n) → V) : koszulWedge π (koszulWedge π f) = 0 := by
  funext I
  rw [koszulWedge_apply, Pi.zero_apply]
  have key : ∀ i ∈ I, koszulSign I i • π i (koszulWedge π f (I.erase i)) =
      ∑ i' ∈ I.erase i, (koszulSign I i * koszulSign (I.erase i) i') •
        π i (π i' (f ((I.erase i).erase i'))) := by
    intro i _
    rw [koszulWedge_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [map_zsmul, smul_smul]
  rw [Finset.sum_congr rfl key, Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, i'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    obtain ⟨hi, hne, hi'⟩ := hp
    simp only
    have hc : π i (π i' (f ((I.erase i').erase i))) = π i' (π i (f ((I.erase i').erase i))) :=
      LinearMap.congr_fun (hπ i i') _
    rw [koszulSign_mul_erase hi hi' (Ne.symm hne), Finset.erase_right_comm, hc, neg_smul,
      neg_add_cancel]
  · rintro ⟨i, i'⟩ hp _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    simp only [Sigma.mk.injEq] at heq
    exact hp.2.1 heq.1
  · rintro ⟨i, i'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · rintro ⟨i, i'⟩ _
    rfl

/-- The anticommutator of the contraction with a family `θ` and the exterior multiplication by
a family `π` that commutes with it is the operator `∑ i, θ i ∘ π i`, applied to every member of
a family. -/
theorem koszulDiff_koszulWedge_add (θ π : Fin n → V →ₗ[k] V)
    (h : ∀ i j, θ i ∘ₗ π j = π j ∘ₗ θ i) (f : Finset (Fin n) → V) :
    koszulDiff θ (koszulWedge π f) + koszulWedge π (koszulDiff θ f) =
      fun I => ∑ i, θ i (π i (f I)) := by
  funext J
  have hc : ∀ i j v, θ i (π j v) = π j (θ i v) := fun i j v => LinearMap.congr_fun (h i j) v
  rw [Pi.add_apply, koszulDiff_apply', koszulWedge_apply]
  -- the contraction of the product
  have h1 : ∀ r ∈ Jᶜ, koszulSign J r • θ r (koszulWedge π f (insert r J)) =
      θ r (π r (f J)) + ∑ i ∈ J, (koszulSign J r * koszulSign (insert r J) i) •
        θ r (π i (f (insert r (J.erase i)))) := by
    intro r hr
    have hr' : r ∉ J := Finset.mem_compl.mp hr
    rw [koszulWedge_apply, Finset.sum_insert hr', map_add, smul_add, map_zsmul, smul_smul,
      koszulSign_insert_self, koszulSign_mul_self, one_smul, Finset.erase_insert hr', map_sum,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : r ≠ i := fun e => hr' (e ▸ hi)
    rw [map_zsmul, smul_smul, Finset.erase_insert_of_ne hne]
  -- the product of the contraction
  have h2 : ∀ i ∈ J, koszulSign J i • π i (koszulDiff θ f (J.erase i)) =
      θ i (π i (f J)) + ∑ r ∈ Jᶜ, (koszulSign J i * koszulSign (J.erase i) r) •
        θ r (π i (f (insert r (J.erase i)))) := by
    intro i hi
    have hcompl : (J.erase i)ᶜ = insert i Jᶜ := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      by_cases hx : x = i
      · simp [hx]
      · simp [hx]
    have hi' : i ∉ Jᶜ := fun hh => (Finset.mem_compl.mp hh) hi
    rw [koszulDiff_apply', hcompl, Finset.sum_insert hi', map_add, smul_add, map_zsmul, smul_smul,
      koszulSign_erase_of_le (le_refl i), koszulSign_mul_self, one_smul, Finset.insert_erase hi,
      hc, map_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_zsmul, smul_smul, hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have h3 : ∑ r ∈ Jᶜ, ∑ i ∈ J, (koszulSign J r * koszulSign (insert r J) i) •
        θ r (π i (f (insert r (J.erase i)))) +
      ∑ i ∈ J, ∑ r ∈ Jᶜ, (koszulSign J i * koszulSign (J.erase i) r) •
        θ r (π i (f (insert r (J.erase i)))) = 0 := by
    rw [Finset.sum_comm (s := J) (t := Jᶜ), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [koszulSign_insert_mul_erase (Finset.mem_compl.mp hr) hi, neg_smul, neg_add_cancel]
  have h4 : ∑ r ∈ Jᶜ, θ r (π r (f J)) + ∑ i ∈ J, θ i (π i (f J)) = ∑ i, θ i (π i (f J)) := by
    rw [add_comm, Finset.sum_add_sum_compl]
  calc _ = (∑ r ∈ Jᶜ, θ r (π r (f J)) + ∑ i ∈ J, θ i (π i (f J))) +
        (∑ r ∈ Jᶜ, ∑ i ∈ J, (koszulSign J r * koszulSign (insert r J) i) •
            θ r (π i (f (insert r (J.erase i)))) +
          ∑ i ∈ J, ∑ r ∈ Jᶜ, (koszulSign J i * koszulSign (J.erase i) r) •
            θ r (π i (f (insert r (J.erase i))))) := by abel
    _ = _ := by rw [h3, h4, add_zero]

/-- A linear map that intertwines two families of endomorphisms intertwines the exterior
multiplications by them. -/
theorem koszulWedge_compLeft_of_comm (π : Fin n → V →ₗ[k] V) (π' : Fin n → W →ₗ[k] W)
    (g : V →ₗ[k] W) (hg : ∀ i v, g (π i v) = π' i (g v)) (f : Finset (Fin n) → V) :
    koszulWedge π' (g.compLeft (Finset (Fin n)) f) =
      g.compLeft (Finset (Fin n)) (koszulWedge π f) := by
  funext I
  simp only [koszulWedge_apply, LinearMap.compLeft_apply, Function.comp_apply, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg]

/-- The multiplication by the sign `(-1)^|I|` at every set `I` of indices. -/
def koszulTwist (k : Type) [CommRing k] (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun I => ((-1 : ℤ) ^ I.card) • LinearMap.proj I

/-- The value of the sign twist at a set of indices. -/
theorem koszulTwist_apply (f : Finset (Fin n) → V) (I : Finset (Fin n)) :
    koszulTwist k n V f I = ((-1 : ℤ) ^ I.card) • f I := by
  simp [koszulTwist]

/-- The sign twist anticommutes with the contraction with a family of endomorphisms. -/
theorem koszulDiff_koszulTwist (θ : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V) :
    koszulDiff θ (koszulTwist k n V f) = -koszulTwist k n V (koszulDiff θ f) := by
  funext J
  have h := koszulDiff_sign θ f J
  have e : (fun J' : Finset (Fin n) => ((-1 : ℤ) ^ J'.card) • f J') = koszulTwist k n V f := by
    funext I
    rw [koszulTwist_apply]
  rw [e] at h
  rw [h, Pi.neg_apply, koszulTwist_apply, pow_succ, mul_neg_one, neg_smul]

/-- The sign twist anticommutes with the exterior multiplication by a family of
endomorphisms. -/
theorem koszulWedge_koszulTwist (π : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V) :
    koszulWedge π (koszulTwist k n V f) = -koszulTwist k n V (koszulWedge π f) := by
  funext I
  rw [Pi.neg_apply, koszulTwist_apply, koszulWedge_apply, koszulWedge_apply, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc : I.card = (I.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  rw [koszulTwist_apply, map_zsmul, hc, pow_succ, mul_neg_one, neg_smul, neg_neg, smul_comm]

end Soergel
