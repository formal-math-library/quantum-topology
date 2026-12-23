/-
Acyclic pieces of glued pairs of spaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairLaws
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Swap

/-!
# Acyclic pieces of glued pairs of spaces

Acyclic pieces with their standard orientation are units for the products of orientations, and the
pieces of a disjoint union can be exchanged.

## Main statements

* `StatementNotions.OpenModuli.IsPairGluing.isProduct_one_left_iff`
* `StatementNotions.OpenModuli.IsPairGluing.isProduct_one_right_iff`
* `StatementNotions.OpenModuli.IsPairGluing.swap`
* `StatementNotions.OpenModuli.IsPairGluing.comp`
-/

open Set Topology DetCohomology Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A subcomplex with an acyclic quotient has the same cohomology. -/
theorem isQuis_of_isQuis_zeroApprox {M₀ M₁ N₀ N₁ P₀ P₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]
    [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] {d : M₀ →ₗ[ℤ] M₁}
    {d' : N₀ →ₗ[ℤ] N₁} {d'' : P₀ →ₗ[ℤ] P₁} {α : Square d' d} {β : Square d d''}
    (h : IsShortExact α β) (h'' : (zeroApprox d'').IsQuis) : α.IsQuis := by
  have hd := isQuis_zeroApprox_iff.1 h''
  refine ⟨fun m _ hm => h.injective₀ (hm.trans (map_zero _).symm), fun n hn => ?_,
    fun y n hy => ?_, fun n => ?_⟩
  · obtain ⟨m, rfl⟩ := (h.exact₀ n).1 (hd.1 (by rw [β.comm, hn, map_zero, map_zero]))
    exact ⟨m, h.injective₁ (by rw [← α.comm, hn, map_zero]), rfl⟩
  · obtain ⟨m, rfl⟩ := (h.exact₀ n).1 (hd.1 (by
      rw [β.comm, ← hy, h.exact₁.apply_apply_eq_zero, map_zero]))
    exact ⟨m, h.injective₁ (by rw [hy, α.comm])⟩
  · obtain ⟨p, hp⟩ := hd.2 (β.φ₁ n)
    obtain ⟨m, rfl⟩ := h.surjective₀ p
    obtain ⟨y, hy⟩ := (h.exact₁ (n - d m)).1 (by rw [map_sub, ← hp, β.comm, sub_self])
    exact ⟨y, m, by rw [hy, sub_add_cancel]⟩

namespace IsPairGluing

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {i : C(X, Z)} {j : C(Y, Z)}
  {a : Orientation (relCoboundary A)} {b : Orientation (relCoboundary B)}
  {c : Orientation (relCoboundary C)}

/-- The standard orientation of an acyclic first piece is a unit. -/
theorem isProduct_one_left_iff (h : IsPairGluing A B C i j) (ha : a.IsOne)
    (hj : (relRestrict j h.mapsTo_right).IsQuis) :
    IsProduct h.extension (relRestrict j h.mapsTo_right) a.toLine b.toLine c.toLine ↔
      c.map hj = b := by
  obtain ⟨h', ha⟩ := ha
  obtain ⟨r⟩ := c.nonempty_res
  rw [isProduct_one_left h.isShortExact h' hj r ha, Orientation.map_eq_iff]

theorem extension_comp_self (h : IsPairGluing A B C i j) (hi : MapsTo i A C) :
    h.extension.comp (relRestrict i hi) = Square.id _ :=
  square_ext' (fun f => Subtype.ext (funext fun x => h.extension_apply f x)) fun c =>
    Subtype.ext (funext fun _ => funext fun _ => funext fun p => h.extension_map c p)

/-- The standard orientation of an acyclic second piece is a unit. -/
theorem isProduct_one_right_iff (h : IsPairGluing A B C i j) (hb : b.IsOne) {hi : MapsTo i A C}
    (hi' : (relRestrict i hi).IsQuis) :
    IsProduct h.extension (relRestrict j h.mapsTo_right) a.toLine b.toLine c.toLine ↔
      c.map hi' = a := by
  obtain ⟨h'', hb⟩ := hb
  obtain ⟨r⟩ := a.nonempty_res
  have hα := isQuis_of_isQuis_zeroApprox h.isShortExact h''
  have key : (a.map hα).map hi' = a := by
    rw [Orientation.map_map]
    exact a.map_eq_self _ (h.extension_comp_self hi)
  rw [isProduct_one_right h.isShortExact h'' hα r hb, eq_comm, ← Orientation.map_eq_iff hα]
  exact ⟨fun e => e ▸ key, fun e => Orientation.map_injective hi' (key.trans e.symm)⟩

/-- The pieces of a disjoint union can be exchanged, up to sign. -/
theorem swap (h : IsPairGluing A B C i j) (h' : IsPairGluing B A C j i) (ra : Res (relCoboundary A))
    (rb : Res (relCoboundary B))
    (hc : IsProduct h.extension (relRestrict j h.mapsTo_right) a.toLine b.toLine c.toLine) :
    IsProduct h'.extension (relRestrict i h'.mapsTo_right) b.toLine a.toLine
      (((-1) ^ ((ra.1.cx.rk₀ + ra.1.cx.rk₁) * (rb.1.cx.rk₀ + rb.1.cx.rk₁)) : ℤ) • c.toLine) :=
  IsProduct.swap h.isShortExact h'.isShortExact (h.extension_comp_self _)
    (h'.extension_comp_self _) ra rb hc

/-- A glued pair can be replaced by a homeomorphic one. -/
theorem comp {T : Type u} [TopologicalSpace T] {F : Set T} {p : C(Z, T)}
    (h : IsPairGluing A B C i j) (hp : IsOpenEmbedding p) (hs : Surjective p)
    (hF : ∀ z, z ∈ C ↔ p z ∈ F) : IsPairGluing A B F (p.comp i) (p.comp j) := by
  have hr : ∀ z, p z ∈ range (p.comp j) ↔ z ∈ range j := fun z =>
    exists_congr fun y => hp.injective.eq_iff
  refine ⟨hp.comp h.left, hp.comp h.right, fun t => ?_, ?_, fun x => ?_, fun y => ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := hs t
    exact (h.mem_range z).imp (fun ⟨x, hx⟩ => ⟨x, congrArg p hx⟩) fun ⟨y, hy⟩ => ⟨y, congrArg p hy⟩
  · have : F = p '' C := by
      ext t
      obtain ⟨z, rfl⟩ := hs t
      rw [← hF, hp.injective.mem_set_image]
    rw [this]
    exact hp.isOpenMap _ h.isOpen
  · rw [h.mem_left, hF, ← hr]
    rfl
  · rw [h.mem_right, hF]
    rfl
  · obtain ⟨e, he⟩ := h.exists_cocycle c
    exact ⟨⟨e.1, e.2.trans, e.2.homotopic, fun r hr => e.2.eq_zero r fun t => (hF _).2 (hr t)⟩,
      fun r s hrs => he r s fun t => hp.injective (hrs t)⟩

end IsPairGluing

end StatementNotions.OpenModuli
