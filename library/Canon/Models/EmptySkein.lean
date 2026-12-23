import Canon.Skein.Module.Basic

noncomputable section

open Set LaurentPolynomial
open scoped Manifold ContDiff

namespace EmptySkein

section Links

variable {M : Type*} [TopologicalSpace M]

/-- Links joined by a chain of isotopies have empty ribbons together: an isotopy carries the ribbon
onto the ribbon by a map, so it keeps the ribbon empty or nonempty.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem ribbon_eq_empty_iff_of_eqvGen {L L' : FramedLink M}
    (h : Relation.EqvGen FramedLink.Isotopic L L') : L.ribbon = ∅ ↔ L'.ribbon = ∅ := by
  induction h with
  | rel L L' h =>
    obtain ⟨φ, -, hφ⟩ := h
    rw [← hφ, image_eq_empty]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A link with a nonempty ribbon is not in the isotopy class of the empty link.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem mk_ne_mk_empty {L : FramedLink M} (hL : L.ribbon.Nonempty) :
    (Quot.mk _ L : FramedLinkClass M) ≠ Quot.mk _ (FramedLink.empty M) := by
  intro h
  have he : (FramedLink.empty M).ribbon = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.elim
  exact hL.ne_empty ((ribbon_eq_empty_iff_of_eqvGen (Quot.eqvGen_exact h)).2 he)

/-- If a chart `β` pulls the ribbon of `L` back to `S` and `p ∈ S`, the ribbon of `L` is nonempty.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem ribbon_nonempty_of_preimage {β : C(SkeinCube, M)} {L : FramedLink M}
    {S : Set SkeinCube} (h : β ⁻¹' L.ribbon = S) {p : SkeinCube} (hp : p ∈ S) :
    L.ribbon.Nonempty :=
  ⟨β p, show p ∈ β ⁻¹' L.ribbon by rw [h]; exact hp⟩

end Links

/-- The point `(x, y, z)` of the cube `[-1,1]³`, for coordinates in `[-1,1]`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
def cubePoint (x y z : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : SkeinCube :=
  ⟨(x, y, z), ⟨⟨hx.1, hy.1, hz.1⟩, ⟨hx.2, hy.2, hz.2⟩⟩⟩

/-- The crossing picture is nonempty: it holds the top of the overstrand, `(0, 0, ½)`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem cubePoint_mem_crossingRibbon :
    cubePoint 0 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) ∈ Kauffman.crossingRibbon :=
  Or.inl ⟨by norm_num [cubePoint], by norm_num [cubePoint]⟩

/-- The A-smoothing picture is nonempty: it holds `(½, ½, 0)`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem cubePoint_mem_aSmoothingRibbon :
    cubePoint (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) ∈
      Kauffman.aSmoothingRibbon := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num [cubePoint, abs_of_pos]

/-- The B-smoothing picture is nonempty: it holds `(0, ½, 0)`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem cubePoint_mem_bSmoothingRibbon :
    cubePoint 0 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) ∈
      Kauffman.bSmoothingRibbon :=
  ⟨rfl, Or.inl (by norm_num [cubePoint])⟩

/-- The unknot picture is nonempty: it holds `(½, 0, 0)`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem cubePoint_mem_unknotRibbon :
    cubePoint (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num) ∈ Kauffman.unknotRibbon :=
  ⟨rfl, by norm_num [cubePoint], by norm_num [cubePoint]⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- `[∅] ≠ 0` in `K_A(M)` when `R` is nontrivial and the loop value vanishes, `A² + A⁻² = 0`: the
coefficient of the empty class kills every Kauffman relation of `(M, o)` and is `1` on `[∅]`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem emptySkein_ne_zero_of_loop_eq_zero [Nontrivial R]
    (hA : ((A ^ (2 : ℤ) : Rˣ) : R) + ((A ^ (-2 : ℤ) : Rˣ) : R) = 0) :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (FramedLink.empty M)) 1) :
      Kauffman.skeinModule M o R A) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro hmem
  have hle : Submodule.span R (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) ''
      Kauffman.skeinRelations M o) ≤
        LinearMap.ker (Finsupp.lapply (Quot.mk _ (FramedLink.empty M) : FramedLinkClass M)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.mapRange_apply]
    rcases hx with ⟨β, -, L, L₀, L₁, -, -, h, h₀, h₁, -, rfl⟩ | ⟨β, -, L, L', -, h', rfl⟩
    · have n := mk_ne_mk_empty (ribbon_nonempty_of_preimage h cubePoint_mem_crossingRibbon)
      have n₀ := mk_ne_mk_empty (ribbon_nonempty_of_preimage h₀ cubePoint_mem_aSmoothingRibbon)
      have n₁ := mk_ne_mk_empty (ribbon_nonempty_of_preimage h₁ cubePoint_mem_bSmoothingRibbon)
      rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne' n,
        Finsupp.single_eq_of_ne' n₀, Finsupp.single_eq_of_ne' n₁, sub_zero, sub_zero, map_zero]
    · have n' : (Quot.mk _ L' : FramedLinkClass M) ≠ Quot.mk _ (FramedLink.empty M) :=
        mk_ne_mk_empty ⟨β (cubePoint (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num)), by
          rw [h']; exact Or.inr ⟨_, cubePoint_mem_unknotRibbon, rfl⟩⟩
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' n', zero_add]
      rcases eq_or_ne (Quot.mk _ L : FramedLinkClass M) (Quot.mk _ (FramedLink.empty M))
        with hL | hL
      · rw [hL, Finsupp.single_eq_same, map_add, eval₂_T, eval₂_T, hA]
      · rw [Finsupp.single_eq_of_ne' hL, map_zero]
  have h1 := hle hmem
  rw [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- `[∅] ≠ 0` in `K_1(M; ZMod 2)` for every smooth oriented 3-manifold `(M, o)`: at `A = 1` over
`ZMod 2` the loop value `-(A² + A⁻²) = -2` is `0`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem emptySkein_ne_zero_zmod_two :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (FramedLink.empty M)) 1) :
      Kauffman.skeinModule M o (ZMod 2) 1) ≠ 0 :=
  emptySkein_ne_zero_of_loop_eq_zero M o (ZMod 2) 1 (by rw [one_zpow, one_zpow, Units.val_one]; rfl)

/-- The primitive eighth root of unity `A = e^{iπ/4}`, as a unit of `ℂ`; its loop value
`-(A² + A⁻²) = -(i - i)` is `0`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
def eighthRoot : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi / 4 * Complex.I)) (Complex.exp_ne_zero _)

/-- `A² + A⁻² = 0` at `A = e^{iπ/4}`: the sum is `e^{iπ/2} + e^{-iπ/2} = 2 cos (π/2) = 0`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem eighthRoot_loop_eq_zero :
    ((eighthRoot ^ (2 : ℤ) : ℂˣ) : ℂ) + ((eighthRoot ^ (-2 : ℤ) : ℂˣ) : ℂ) = 0 := by
  have hc := Complex.cos_pi_div_two
  rw [Complex.cos, div_eq_zero_iff, or_iff_left two_ne_zero] at hc
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, eighthRoot, Units.val_mk0,
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← hc]
  congr 2 <;> push_cast <;> ring

/-- `[∅] ≠ 0` in the complex skein module `K_A(M; ℂ)` at `A = e^{iπ/4}`, for every smooth oriented
3-manifold `(M, o)`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem emptySkein_ne_zero_eighthRoot :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (FramedLink.empty M)) 1) :
      Kauffman.skeinModule M o ℂ eighthRoot) ≠ 0 :=
  emptySkein_ne_zero_of_loop_eq_zero M o ℂ eighthRoot eighthRoot_loop_eq_zero

end EmptySkein
