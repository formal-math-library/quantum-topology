/-
The tower of a doubled surface from its circles in shifted order.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.DoubledSections

/-!
# The tower of a doubled surface from its circles in shifted order

The circles of the two copies of a bordered surface, read from one of them on and with one sign,
have all that the tower of a coherent surface asks for: they are capped, they generate normally
what capping kills, they have sections over the capped group and their product is a product of
commutators.

## Main results

* `Manifold3.CyclicSurgery.Tower.exists_injective_doubled_shift`

This file contains lemmas and auxiliary definitions only.
-/

open Function Monoid Surface Port.SurfaceWord Fin.NatCast

namespace Manifold3.CyclicSurgery.Tower

universe u

/-- Sections allow the marked elements to be inverted. -/
theorem HasSections.zpow_units {G P : Type u} [Group G] [Group P] {J : Type*} {p : G →* P}
    {e : J → G} (h : HasSections p e) (δ : ℤˣ) : HasSections p fun j => e j ^ (δ : ℤ) := by
  intro E V _ _ π ι hπ hι hker hconj r hr
  have hδ : (δ : ℤ) * δ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  obtain ⟨s, hs, hsr⟩ := h E V π ι hπ hι hker hconj (fun j => r j ^ (δ : ℤ)) fun j => by
    rw [map_zpow, hr, ← zpow_mul, hδ, zpow_one]
  exact ⟨s, hs, fun j => by rw [map_zpow, hsr, ← zpow_mul, hδ, zpow_one]⟩

variable {g m : ℕ} {B U : Type} [Group B]
  {θB : FreeGroup ((Fin g × Fin 2) ⊕ (Fin g × Fin 2)) →* B}
  (hB : Surjective θB) (hkerB : θB.ker = Subgroup.normalClosure {doubledRelator g})
  {p : B →* Coprod (PresentedGroup {orientableWord g}) (PresentedGroup {orientableWord g})}
  (hpl : p.comp (θB.comp (FreeGroup.map Sum.inl)) =
    Coprod.inl.comp (PresentedGroup.mk {orientableWord g}))
  (hpr : p.comp (θB.comp (FreeGroup.map Sum.inr)) =
    Coprod.inr.comp (PresentedGroup.mk {orientableWord g}))

include hB hkerB hpl hpr in
/-- **The tower from the circles in shifted order.**  If, up to conjugation and inversion, the
first copies of the circles of a bordered surface are the letters and one that becomes the joined
circle, and each strand conjugates a circle of the first copy to the next of the second, counted
from the circle `i` and with the sign `δ`, then `B * F(U)` maps to a group as in
`exists_injective_doubled`. -/
theorem exists_injective_doubled_shift (hg : 1 ≤ g)
    (jb : Bool → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Coprod B (FreeGroup U))
    (hjp : ∀ d, p (Coprod.lift (MonoidHom.id B) 1 (jb true d)) = Coprod.inl (capAll g m d))
    (hjm : ∀ d, p (Coprod.lift (MonoidHom.id B) 1 (jb false d)) = Coprod.inr (capAll g m d))
    {σ : Fin (m + 1) → Option U} (hσ : Bijective σ)
    (hnone : ∀ j, σ j = none → ∃ (z : B) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Coprod.lift (MonoidHom.id B) (1 : FreeGroup U →* B) (jb true (peripheralWord g m j)) =
        z * θB (FreeGroup.map Sum.inl (orientableWord g)) ^ ε * z⁻¹)
    (hsome : ∀ j u, σ j = some u → ∃ (z : Coprod B (FreeGroup U)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      jb true (peripheralWord g m j) = z * Coprod.inr (FreeGroup.of u) ^ ε * z⁻¹)
    (i : Fin (m + 1)) (δ : ℤˣ) {c : ℕ → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)}
    (hc : ∀ j : ℕ, c j = peripheralWord g m (i + (j : Fin (m + 1))) ^ (δ : ℤ))
    (s : ℕ → Coprod B (FreeGroup U))
    (conj : ∀ j < m + 1, s j * jb true (c j) * (s j)⁻¹ = jb false (c (j + 1)))
    {dist : ℕ} (hdist : 2 ≤ dist) {k : ℤ} (hk : IsCoprime k (dist : ℤ)) :
    ∃ (W : Type) (_ : Group W) (ψ : Coprod B (FreeGroup U) →* W) (T : W),
      (∀ d, T * ψ (jb false d) * T⁻¹ = ψ (jb true d)) ∧
      strandWord (fun j => ψ (s j)) (fun _ => T) (m + 1) ^ dist * ψ (jb true (c 0)) ^ k = 1 ∧
      Injective (ψ.comp Coprod.inl) := by
  have hcj : (fun j : Fin (m + 1) => c j) = fun j => peripheralWord g m (i + j) ^ (δ : ℤ) :=
    funext fun j => by rw [hc, Fin.cast_val_eq_self]
  have hsign : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ε * δ = 1 ∨ ε * δ = -1 := fun ε hε =>
    Int.isUnit_iff.1 ((Int.isUnit_iff.2 hε).mul δ.isUnit)
  refine exists_injective_doubled hB hkerB (PresentedGroup.mk_surjective _)
    (by ext x; exact PresentedGroup.mk_eq_one_iff) hpl hpr hg (jb true) (jb false) (capAll g m)
    hjp hjm (fun x => ?_) m.succ_pos c (by rw [hc, hc, Fin.natCast_self, Nat.cast_zero])
    (fun j _ => by rw [hc, map_zpow, capAll_peripheralWord, one_zpow]) ?_ ?_ ?_ s conj
    (σ := σ ∘ (i + ·)) (hσ.comp (Equiv.addLeft i).bijective) (fun j hj => ?_)
    (fun j u hj => ?_) hdist hk
  · obtain ⟨a, rfl⟩ := PresentedGroup.mk_surjective _ x
    exact ⟨handleHom g m a, by rw [← mk_capExcept (Fin.last m), capExcept_handleHom]⟩
  · refine ker_capAll_le.trans (Subgroup.normalClosure_le_normal ?_)
    rintro _ ⟨j, rfl⟩
    obtain ⟨j, rfl⟩ := (Equiv.addLeft i).surjective j
    have h := zpow_mem (Subgroup.subset_normalClosure (Set.mem_range_self j) :
      c (j : ℕ) ∈ Subgroup.normalClosure (Set.range fun j : Fin (m + 1) => c j)) (δ : ℤ)
    rwa [hc, Fin.cast_val_eq_self, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      zpow_one] at h
  · rw [hcj]
    exact ((hasSections_capAll hg).restrict (i + ·) (add_right_injective i)).zpow_units δ
  · have h := prod_peripheralWord_mem_commutator g m
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_list_prod, List.map_ofFn, List.prod_ofFn]
      at h ⊢
    simp only [comp_def, congrFun hcj, map_zpow, Finset.prod_zpow] at h ⊢
    have e := Equiv.prod_comp (Equiv.addLeft i) fun j => Abelianization.of (peripheralWord g m j)
    simp only [Equiv.coe_addLeft] at e
    rw [e, h, one_zpow]
  · obtain ⟨z, ε, hε, hz⟩ := hnone _ hj
    exact ⟨z, ε * δ, hsign ε hε, by
      rw [congrFun hcj j, map_zpow, map_zpow, hz, conj_zpow, ← zpow_mul]⟩
  · obtain ⟨z, ε, hε, hz⟩ := hsome _ u hj
    exact ⟨z, ε * δ, hsign ε hε, by rw [congrFun hcj j, map_zpow, hz, conj_zpow, ← zpow_mul]⟩

end Manifold3.CyclicSurgery.Tower
