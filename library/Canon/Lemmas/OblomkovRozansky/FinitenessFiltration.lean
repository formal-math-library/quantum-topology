import Canon.Lemmas.CassonGordon.Twisted.DualFinite

/-!
# Finite generation of homology through a filtration

Over a Noetherian ring let the cycles `Z` and the boundaries `B` lie in a module with a decreasing
filtration, finite on the cycles.  If the cycles of each step are finitely generated modulo the
boundaries and the next step, then `Z ⧸ B` is finitely generated.  For two maps `a` and `b` of
filtered modules with `b ∘ a = 0` it is enough that the homology of the associated graded maps is
finitely generated in each step: the graded maps only enter as congruences modulo the next step,
so no grading has to be split off, and components of the maps that raise the filtration by any
amount are allowed.

## Main results

* `Submodule.finite_quotient_submoduleOf_iff`: finite generation of a subquotient.
* `Submodule.exists_fg_le_sup_of_filtration`: the filtration lemma.
* `LinearMap.exists_fg_ker_le_sup_of_filtration`: its form for a filtered complex.
-/

open Submodule

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

namespace Submodule

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A subquotient is finitely generated exactly when the larger submodule is finitely generated
modulo the smaller one. -/
theorem finite_quotient_submoduleOf_iff {Z B : Submodule R M} :
    Module.Finite R (Z ⧸ B.submoduleOf Z) ↔ ∃ S : Submodule R M, S.FG ∧ Z ≤ S ⊔ B := by
  constructor
  · intro h
    obtain ⟨G, hG, -, hle⟩ := exists_fg_le_sup_of_fg_map (B.submoduleOf Z).mkQ
      (P := ⊤) (B := B.submoduleOf Z)
      (by rw [Submodule.map_top, Submodule.range_mkQ]; exact Module.Finite.fg_top)
      fun x _ hx => (Submodule.Quotient.mk_eq_zero _).1 hx
    refine ⟨G.map Z.subtype, hG.map _, fun x hx => ?_⟩
    obtain ⟨g, hg, b, hb, hsum⟩ := Submodule.mem_sup.1 (hle (mem_top (x := ⟨x, hx⟩)))
    exact Submodule.mem_sup.2
      ⟨g, mem_map_of_mem hg, b, hb, congrArg Subtype.val hsum⟩
  · rintro ⟨S, hS, hle⟩
    obtain ⟨G, hG, hGZ, hle'⟩ := exists_fg_le_sup_inf hS hle
    have : Module.Finite R G := Module.Finite.of_fg hG
    refine Module.Finite.of_surjective
      ((B.submoduleOf Z).mkQ ∘ₗ Submodule.inclusion hGZ) fun y => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨g, hg, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle' hx)
    exact ⟨⟨g, hg⟩, (Submodule.Quotient.eq _).2 (show g - (g + b) ∈ B by simpa using hb.2)⟩

/-- If the elements of `Z` of each step of a decreasing filtration that is finite on `Z` are
finitely generated modulo `B` and the next step, then `Z` is finitely generated modulo `B`. -/
theorem exists_fg_le_sup_of_filtration {Z B : Submodule R M} (hBZ : B ≤ Z)
    (F : ℕ → Submodule R M) (m : ℕ) (h0 : Z ≤ F 0) (hm : Z ⊓ F m ≤ B)
    (h : ∀ w < m, ∃ S : Submodule R M, S.FG ∧ Z ⊓ F w ≤ S ⊔ (B ⊔ F (w + 1))) :
    ∃ S : Submodule R M, S.FG ∧ S ≤ Z ∧ Z ≤ S ⊔ B := by
  suffices key : ∀ k ≤ m, ∃ S : Submodule R M, S.FG ∧ S ≤ Z ∧ Z ≤ S ⊔ (B ⊔ Z ⊓ F k) by
    obtain ⟨S, hS, hSZ, hle⟩ := key m le_rfl
    exact ⟨S, hS, hSZ, hle.trans (sup_le_sup_left (sup_le le_rfl hm) S)⟩
  intro k hk
  induction k with
  | zero => exact ⟨⊥, fg_bot, bot_le, fun x hx =>
      mem_sup_right (mem_sup_right ⟨hx, h0 hx⟩)⟩
  | succ k ih =>
    obtain ⟨S, hS, hSZ, hle⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨S₁, hS₁, hle₁⟩ := h k hk
    obtain ⟨G, hG, hGP, hleG⟩ := exists_fg_le_sup_inf hS₁ hle₁
    refine ⟨S ⊔ G, hS.sup hG, sup_le hSZ (hGP.trans inf_le_left), hle.trans ?_⟩
    refine sup_le (le_sup_of_le_left le_sup_left) (sup_le (le_sup_of_le_right le_sup_left)
      (hleG.trans (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_right ?_))))
    rintro x ⟨⟨hxZ, -⟩, hx⟩
    obtain ⟨b, hb, y, hy, rfl⟩ := mem_sup.1 hx
    exact mem_sup.2 ⟨b, hb, y, ⟨by simpa using Z.sub_mem hxZ (hBZ hb), hy⟩, rfl⟩

end Submodule

namespace LinearMap

variable {U V W : Type*} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The homology of a filtered complex is finitely generated when that of each step of the
associated graded complex is: the maps `a₀` and `b₀` of the graded complex agree with `a` and `b`
modulo the next step of the filtration. -/
theorem exists_fg_ker_le_sup_of_filtration (a a₀ : U →ₗ[R] V) (b b₀ : V →ₗ[R] W)
    (hab : b ∘ₗ a = 0) (FU : ℕ → Submodule R U) (FV : ℕ → Submodule R V)
    (FW : ℕ → Submodule R W) (m : ℕ) (h0 : ∀ x, b x = 0 → x ∈ FV 0)
    (hm : ∀ x ∈ FV m, b x = 0 → x ∈ range a)
    (ha : ∀ w, ∀ u ∈ FU w, a u - a₀ u ∈ FV (w + 1))
    (hb : ∀ w, ∀ x ∈ FV w, b x - b₀ x ∈ FW (w + 1))
    (h : ∀ w < m, ∃ S : Submodule R V, S.FG ∧
      FV w ⊓ (FW (w + 1)).comap b₀ ≤ S ⊔ ((FU w).map a₀ ⊔ FV (w + 1))) :
    ∃ S : Submodule R V, S.FG ∧ S ≤ ker b ∧ ker b ≤ S ⊔ range a := by
  refine exists_fg_le_sup_of_filtration (range_le_ker_iff.2 hab) FV m h0
    (fun x hx => hm x hx.2 hx.1) fun w hw => ?_
  obtain ⟨S, hS, hle⟩ := h w hw
  refine ⟨S, hS, fun x ⟨hxb, hxF⟩ => ?_⟩
  have hx₀ : x ∈ (FW (w + 1)).comap b₀ := by
    simpa [mem_ker.1 hxb] using hb w x hxF
  obtain ⟨s, hs, y, hy, rfl⟩ := mem_sup.1 (hle ⟨hxF, hx₀⟩)
  obtain ⟨_, ⟨u, hu, rfl⟩, z, hz, rfl⟩ := mem_sup.1 hy
  exact mem_sup.2 ⟨s, hs, a₀ u + z, mem_sup.2 ⟨a u, mem_range_self a u, z - (a u - a₀ u),
    sub_mem hz (ha w u hu), by abel⟩, rfl⟩

end LinearMap
