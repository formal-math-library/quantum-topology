/-
Orientations of complexes under maps.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Interchange
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceOrientation

/-!
# Orientations of complexes and maps

Maps of complexes that are bijective on cohomology carry orientations, and acyclic complexes have a
standard orientation.

## Main statements

* `StatementNotions.OpenModuli.Orientation.map_eq_iff`
* `StatementNotions.OpenModuli.Orientation.IsOne.map`
-/

open DetCohomology

universe u

namespace StatementNotions.OpenModuli

variable {M₀ M₁ N₀ N₁ P₀ P₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] {d : M₀ →ₗ[ℤ] M₁} {d' : N₀ →ₗ[ℤ] N₁}
  {d'' : P₀ →ₗ[ℤ] P₁} {φ : Square d d'} {ψ : Square d' d''}

/-- If a composite and its second factor are bijective on cohomology, so is the first. -/
theorem isQuis_of_comp (h : (φ.comp ψ).IsQuis) (hψ : ψ.IsQuis) : φ.IsQuis := by
  refine ⟨fun m hm h' => h.inj₀ m hm ?_, fun n hn => ?_, fun y n hy => h.inj₁ y (ψ.φ₀ n) ?_,
    fun n => ?_⟩
  · exact (congrArg ψ.φ₀ h').trans (map_zero _)
  · obtain ⟨m, hm, hmn⟩ := h.surj₀ (ψ.φ₀ n) (by rw [ψ.comm, hn, map_zero])
    refine ⟨m, hm, sub_eq_zero.1 (hψ.inj₀ _ ?_ ?_)⟩
    · rw [map_sub, φ.comm, hm, map_zero, hn, sub_zero]
    · rw [map_sub, sub_eq_zero]
      exact hmn
  · exact (congrArg ψ.φ₁ hy).trans (ψ.comm n).symm
  · obtain ⟨y, p, hy⟩ := h.surj₁ (ψ.φ₁ n)
    obtain ⟨m, hm⟩ := hψ.inj₁ (n - φ.φ₁ y) p (by
      rw [map_sub, hy]
      exact add_sub_cancel_left _ _)
    exact ⟨y, m, by rw [hm, add_sub_cancel]⟩

/-- Isomorphisms are bijective on cohomology. -/
theorem isQuis_of_inverse {χ : Square d' d} (h : φ.comp χ = Square.id d)
    (h' : χ.comp φ = Square.id d') : φ.IsQuis := by
  have h₀ := LinearMap.congr_fun (congrArg Square.φ₀ h)
  have h₁ := LinearMap.congr_fun (congrArg Square.φ₁ h)
  have h₀' := LinearMap.congr_fun (congrArg Square.φ₀ h')
  have h₁' := LinearMap.congr_fun (congrArg Square.φ₁ h')
  refine ⟨fun m _ hm => (h₀ m).symm.trans ?_, fun n hn => ⟨χ.φ₀ n, ?_, h₀' n⟩,
    fun y n hy => ⟨χ.φ₀ n, (χ.comm n).trans ?_⟩, fun n => ⟨χ.φ₁ n, 0, ?_⟩⟩
  · exact (congrArg χ.φ₀ hm).trans (map_zero _)
  · rw [χ.comm, hn, map_zero]
  · rw [← hy]
    exact h₁ y
  · rw [map_zero, add_zero]
    exact (h₁' n).symm

/-- Every map of acyclic complexes is bijective on cohomology. -/
theorem isQuis_of_acyclic (h : (zeroApprox d).IsQuis) (h' : (zeroApprox d').IsQuis) : φ.IsQuis := by
  rw [isQuis_zeroApprox_iff] at h h'
  refine ⟨fun m hm _ => h.1 (hm.trans (map_zero d).symm), fun n hn => ⟨0, map_zero d, ?_⟩,
    fun y _ _ => h.2 y, fun n => ⟨0, (h'.2 n).imp fun m hm => ?_⟩⟩
  · rw [map_zero]
    exact (h'.1 (hn.trans (map_zero d').symm)).symm
  · rw [hm, map_zero, zero_add]

namespace Orientation

theorem toLine_injective : Function.Injective (toLine : Orientation d → detLine d) :=
  fun _ _ => Orientation.ext

@[simp] theorem toLine_neg (o : Orientation d) : (-o).toLine = -o.toLine := rfl

theorem neg_neg (o : Orientation d) : - -o = o := toLine_injective (_root_.neg_neg _)

/-- The determinant line of an oriented complex contains resolutions. -/
theorem nonempty_res (o : Orientation d) : Nonempty (Res d) := o.exists_isUnit.nonempty

theorem isUnit (o : Orientation d) (a : Res d) : IsUnit (o.toLine.1 a) := by
  obtain ⟨b, hb⟩ := o.exists_isUnit
  rw [detLine_apply o.toLine b a]
  exact (isUnit_transition b a).mul hb

/-- Complexes with resolutions have orientations. -/
theorem nonempty_of_res (a : Res d) : Nonempty (Orientation d) :=
  have h : ((detLineEquiv a).symm (1 : ℤ)).1 a = 1 := (detLineEquiv a).apply_symm_apply 1
  ⟨⟨_, a, h ▸ isUnit_one⟩⟩

/-- A complex has at most two orientations. -/
theorem eq_or_eq_neg (o o' : Orientation d) : o = o' ∨ o = -o' := by
  obtain ⟨a⟩ := o.nonempty_res
  rcases Int.isUnit_eq_or_eq_neg (o.isUnit a) (o'.isUnit a) with h | h
  · exact .inl (toLine_injective (detLine_ext a h))
  · exact .inr (toLine_injective (detLine_ext a h))

theorem neg_ne (o : Orientation d) : -o ≠ o := fun h => by
  obtain ⟨a⟩ := o.nonempty_res
  exact (o.isUnit a).ne_zero (self_eq_neg.1 (congrArg (fun o => o.toLine.1 a) h).symm)

theorem detLineMap_map (hφ : φ.IsQuis) (o : Orientation d) :
    detLineMap φ hφ (o.map hφ).toLine = o.toLine :=
  detLine_ext o.exists_isUnit.choose
    ((detLineEquiv (o.exists_isUnit.choose.push hφ)).apply_symm_apply _)

/-- A map carries an orientation to another one if and only if it pulls the generators back. -/
theorem map_eq_iff (hφ : φ.IsQuis) {o : Orientation d} {o' : Orientation d'} :
    o.map hφ = o' ↔ o.toLine = detLineMap φ hφ o'.toLine := by
  refine ⟨fun h => by rw [← h, detLineMap_map], fun h => toLine_injective ?_⟩
  obtain ⟨a⟩ := o.nonempty_res
  exact (detLineMap_bijective φ hφ a).1 ((detLineMap_map hφ o).trans h)

theorem map_eq_self {φ : Square d d} (hφ : φ.IsQuis) (h : φ = Square.id d) (o : Orientation d) :
    o.map hφ = o := by
  subst h
  exact (map_eq_iff hφ).2 rfl

theorem map_congr {χ : Square d d'} (hφ : φ.IsQuis) (hχ : χ.IsQuis) (h : φ = χ)
    (o : Orientation d) : o.map hφ = o.map hχ := by
  subst h
  rfl

theorem map_map (hφ : φ.IsQuis) (hψ : ψ.IsQuis) (o : Orientation d) :
    (o.map hφ).map hψ = o.map (hφ.comp hψ) := by
  refine ((map_eq_iff (hφ.comp hψ)).2 ?_).symm
  rw [detLineMap_comp hφ hψ, LinearMap.comp_apply, detLineMap_map, detLineMap_map]

theorem map_neg (hφ : φ.IsQuis) (o : Orientation d) : (-o).map hφ = -o.map hφ :=
  (map_eq_iff hφ).2 (by rw [toLine_neg, toLine_neg, _root_.map_neg, detLineMap_map])

theorem map_injective (hφ : φ.IsQuis) : Function.Injective (map hφ) := fun o o' h =>
  toLine_injective (by rw [← detLineMap_map hφ, h, detLineMap_map])

/-- Every orientation of the target of a map is carried from one of the source. -/
theorem exists_map_eq [h : Nonempty (Res d)] (hφ : φ.IsQuis) (o' : Orientation d') :
    ∃ o : Orientation d, o.map hφ = o' :=
  ⟨⟨detLineMap φ hφ o'.toLine, h.some, o'.isUnit _⟩, (map_eq_iff hφ).2 rfl⟩

section Product

variable {α : Square d' d} {β : Square d d''} {a : Orientation d'} {b : Orientation d''}
  {c c' : Orientation d}

/-- Orientations of a subcomplex and the quotient have a product. -/
theorem exists_isProduct (h : IsShortExact α β) (a : Orientation d') (b : Orientation d'') :
    ∃ c : Orientation d, IsProduct α β a.toLine b.toLine c.toLine := by
  obtain ⟨ra⟩ := a.nonempty_res
  obtain ⟨rb⟩ := b.nonempty_res
  obtain ⟨ω, hω⟩ := OpenModuli.exists_isProduct h ra rb a.toLine b.toLine
  obtain ⟨A⟩ := Adapted.exists_adapted (a'' := rb.1) h ra.2
  refine ⟨⟨ω, ⟨A.approx, A.isQuis h ra.2 rb.2⟩, ?_⟩, hω⟩
  rw [hω ra rb A]
  exact (isUnit_one.neg.pow _).mul ((a.isUnit ra).mul (b.isUnit rb))

theorem eq_of_isProduct (h : IsShortExact α β) (hc : IsProduct α β a.toLine b.toLine c.toLine)
    (hc' : IsProduct α β a.toLine b.toLine c'.toLine) : c = c' := by
  obtain ⟨ra⟩ := a.nonempty_res
  obtain ⟨rb⟩ := b.nonempty_res
  exact toLine_injective (hc.unique hc' h ra rb)

theorem isProduct_neg_left (h : IsProduct α β a.toLine b.toLine c.toLine) :
    IsProduct α β (-a).toLine b.toLine (-c).toLine := by
  simpa only [neg_one_smul, toLine_neg] using h.smul_left (-1)

theorem isProduct_neg_right (h : IsProduct α β a.toLine b.toLine c.toLine) :
    IsProduct α β a.toLine (-b).toLine (-c).toLine := by
  simpa only [neg_one_smul, toLine_neg] using h.smul_right (-1)

end Product

theorem IsOne.unique {o o' : Orientation d} (h : o.IsOne) (h' : o'.IsOne) : o = o' := by
  obtain ⟨h, ho⟩ := h
  obtain ⟨h', ho'⟩ := h'
  exact toLine_injective (detLine_ext _ (ho.trans ho'.symm))

/-- Acyclic complexes have a standard orientation. -/
theorem exists_isOne (h : (zeroApprox d).IsQuis) : ∃ o : Orientation d, o.IsOne :=
  have h1 : ((detLineEquiv ⟨zeroApprox d, h⟩).symm (1 : ℤ)).1 ⟨zeroApprox d, h⟩ = 1 :=
    (detLineEquiv ⟨zeroApprox d, h⟩).apply_symm_apply 1
  ⟨⟨_, _, h1 ▸ isUnit_one⟩, h, h1⟩

/-- Maps preserve the standard orientations. -/
theorem IsOne.map {o : Orientation d} (h : o.IsOne) (hφ : φ.IsQuis) : (o.map hφ).IsOne := by
  obtain ⟨h, ho⟩ := h
  have e : (zeroApprox d).push φ = zeroApprox d' := by
    simp only [Approx.push, zeroApprox, LinearMap.comp_zero]
  refine ⟨e ▸ h.push hφ, ?_⟩
  rw [← ho, ← detLineMap_map hφ o]
  exact congrArg (o.map hφ).toLine.1 (Subtype.ext e.symm)

end Orientation

end StatementNotions.OpenModuli
