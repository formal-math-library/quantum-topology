import Canon.Lemmas.Filtration.Collapse
import Canon.Lemmas.Khovanov.BatsonSeedComplex

/-!
# Degeneration and convergence of the deformed complex over a commutative ring

The filtration of the deformed complex of Batson and Seed is finite, so its boundary depth is
finite for any weights in any commutative ring: the differentials of the late pages vanish, these
pages are the limit page, and the limit page is the graded module of the homology.

* `StandardForms.BatsonSeed.exists_hasBoundaryDepth_of_bounded`: a finite filtration has finite
  boundary depth.
* `StandardForms.BatsonSeed.converges_batsonSeedDifferential`: convergence.
* `StandardForms.BatsonSeed.exists_degeneration_page`: degeneration at a finite page.
-/

namespace StandardForms

namespace BatsonSeed

open Diagram FilteredComplex KhovanovB

/-- A differential that keeps a finite filtration has finite boundary depth. -/
theorem exists_hasBoundaryDepth_of_bounded {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {d : M →ₗ[R] M} {F : ℤ → Submodule R M} {p₀ p₁ : ℤ} (h₀ : ∀ p ≤ p₀, F p = ⊤)
    (h₁ : ∀ p ≥ p₁, F p = ⊥) : ∃ b : ℕ, HasBoundaryDepth d F b := by
  refine ⟨(p₁ - p₀).toNat, fun q x hx => ?_⟩
  by_cases hq : p₁ ≤ q
  · rw [h₁ q hq] at hx
    rw [(Submodule.mem_bot R).1 hx.1]
    exact zero_mem _
  · obtain ⟨y, rfl⟩ := hx.2
    exact Submodule.mem_map_of_mem (by rw [h₀ _ (by omega)]; exact Submodule.mem_top)

variable {R : Type*} [CommRing R] {D : PD} {o : D.Orientation} {s : D.Crossing → ℤˣ}

/-- The spectral sequence of the deformed complex converges to its homology, over any commutative
ring and for any weights. -/
theorem converges_batsonSeedDifferential (hD : D.IsPlanar) (hs : D.IsSignAssignment s)
    (v : D.Component → R) :
    Converges (batsonSeedDifferential R D s v) (batsonSeedDifferential R D s v)
      (fun p => batsonSeedFiltration R D o (-p)) (fun p => batsonSeedFiltration R D o (-p))
      (fun p => batsonSeedFiltration R D o (-p)) := by
  obtain ⟨p₀, p₁, htop, hbot⟩ := exists_batsonSeedFiltration_bounds (R := R) o
  have hdec : ∀ p, batsonSeedFiltration R D o (-(p + 1)) ≤ batsonSeedFiltration R D o (-p) :=
    fun p => batsonSeedFiltration_antitone o (le_add_of_nonneg_right zero_le_one)
  have hle := batsonSeedDifferential_mem_batsonSeedFiltration (R := R) o s v hD
  refine converges_of_bounded _ _ _ _ _ (batsonSeedDifferential_comp_self s v hD hs) hdec hdec
    hdec hle hle (p₀ := p₀) (p₁ := p₁) (fun p hp => by rw [htop p hp, htop p₀ le_rfl])
    (hbot p₁ le_rfl) fun p => ?_
  rw [htop p₀ le_rfl, Submodule.map_top]
  exact inf_le_right

/-- The spectral sequence of the deformed complex degenerates at a finite page, over any
commutative ring and for any weights. -/
theorem exists_degeneration_page (hD : D.IsPlanar) (hs : D.IsSignAssignment s)
    (v : D.Component → R)
    (hd : batsonSeedDifferential R D s v ∘ₗ batsonSeedDifferential R D s v = 0) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ p : ℤ,
      pageDifferential (batsonSeedDifferential R D s v) (batsonSeedDifferential R D s v)
          (batsonSeedDifferential R D s v) (fun p => batsonSeedFiltration R D o (-p))
          (fun p => batsonSeedFiltration R D o (-p)) (fun p => batsonSeedFiltration R D o (-p))
          (fun p => batsonSeedFiltration R D o (-p)) hd hd r p = 0 ∧
        Nonempty (page (batsonSeedDifferential R D s v) (batsonSeedDifferential R D s v)
            (fun p => batsonSeedFiltration R D o (-p)) (fun p => batsonSeedFiltration R D o (-p))
            (fun p => batsonSeedFiltration R D o (-p)) r p ≃ₗ[R]
          pageInfty (batsonSeedDifferential R D s v) (batsonSeedDifferential R D s v)
            (fun p => batsonSeedFiltration R D o (-p)) (fun p => batsonSeedFiltration R D o (-p))
            (fun p => batsonSeedFiltration R D o (-p)) p) := by
  obtain ⟨p₀, p₁, htop, hbot⟩ := exists_batsonSeedFiltration_bounds (R := R) o
  obtain ⟨b, hb⟩ := exists_hasBoundaryDepth_of_bounded (d := batsonSeedDifferential R D s v)
    (F := fun p => batsonSeedFiltration R D o (-p)) htop hbot
  refine ⟨b + 1, fun r hr p =>
    ⟨hb.pageDifferential_eq_zero (batsonSeedFiltration_antitone o) hd (by omega) p, ?_⟩⟩
  obtain ⟨E⟩ := nonempty_page_equiv_grHomology hb (batsonSeedFiltration_antitone o) hd
    (by omega : (b : ℤ) < r) p
  obtain ⟨E', -⟩ := (converges_batsonSeedDifferential (o := o) hD hs v).2 p
  exact ⟨E.trans E'.symm⟩

end BatsonSeed

end StandardForms
