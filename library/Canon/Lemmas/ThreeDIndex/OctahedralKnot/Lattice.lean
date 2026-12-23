/-
The lattice of the vertices of the developed octahedra.
-/
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Frames

/-!
# The lattice of the vertices

The developed tetrahedra are connected through their faces, so any two translated frames differ
by an integral isometry.  In the coordinates of one octahedron the vector at a vertex of any
translate is then an integral null vector `z` with `z 0 ≥ 1`, and `z 0 = 1` only at the six
vertices of that octahedron.

## Main results

* `FundamentalShadowLink.OneComponent.related`: any two translated frames differ by an integral
  isometry.
* `FundamentalShadowLink.OneComponent.exists_coord`: the integral coordinates of a vertex.
* `FundamentalShadowLink.OneComponent.exists_sameFrame`: one frame for the tetrahedra of a layer.
-/

noncomputable section

open Set Topology Matrix
open UpperHalfSpace (minkowskiPairing)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.IdealDeveloping

namespace FundamentalShadowLink.OneComponent

/-- An integral isometry of the Lorentz form. -/
def IsLatticeMap (B : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  Bᵀ * Matrix.diagonal ![1, -1, -1, -1] * B = Matrix.diagonal ![1, -1, -1, -1]

theorem IsLatticeMap.one : IsLatticeMap 1 := by
  simp [IsLatticeMap]

theorem IsLatticeMap.mul {B C : Matrix (Fin 4) (Fin 4) ℤ} (hB : IsLatticeMap B)
    (hC : IsLatticeMap C) : IsLatticeMap (B * C) := by
  rw [IsLatticeMap] at hB hC ⊢
  calc (B * C)ᵀ * Matrix.diagonal ![1, -1, -1, -1] * (B * C)
      = Cᵀ * (Bᵀ * Matrix.diagonal ![1, -1, -1, -1] * B) * C := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hB, hC]

/-- The inverse of an integral isometry. -/
theorem IsLatticeMap.exists_inverse {B : Matrix (Fin 4) (Fin 4) ℤ} (hB : IsLatticeMap B) :
    ∃ C, IsLatticeMap C ∧ B * C = 1 ∧ C * B = 1 := by
  set η : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![1, -1, -1, -1] with hη
  have hη2 : η * η = 1 := by
    rw [hη, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    decide
  have hC : η * Bᵀ * η * B = 1 := by
    rw [Matrix.mul_assoc η, Matrix.mul_assoc η, show Bᵀ * η * B = η from hB, hη2]
  have hC' : B * (η * Bᵀ * η) = 1 := mul_eq_one_comm.1 hC
  refine ⟨η * Bᵀ * η, ?_, hC', hC⟩
  show (η * Bᵀ * η)ᵀ * η * (η * Bᵀ * η) = η
  have h := hB
  calc (η * Bᵀ * η)ᵀ * η * (η * Bᵀ * η)
      = (η * Bᵀ * η)ᵀ * (Bᵀ * η * B) * (η * Bᵀ * η) := by rw [show Bᵀ * η * B = η from h]
    _ = (B * (η * Bᵀ * η))ᵀ * η * (B * (η * Bᵀ * η)) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = η := by rw [hC']; simp

variable {F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2}
  {S : CompleteStructure (InteriorSpace triangulation)}
  {G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

variable (F G) in
/-- Two translated frames differ by an integral isometry. -/
def Related (p q : (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) × (Bool × Fin 4)) :
    Prop :=
  ∃ B, IsLatticeMap B ∧
    linearOf p.1 ∘ₗ frame F G p.2 = (linearOf q.1 ∘ₗ frame F G q.2) ∘ₗ realMap B

namespace Related

variable {p q r : (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) × (Bool × Fin 4)}

theorem refl : Related F G p p :=
  ⟨1, IsLatticeMap.one, by rw [realMap_one, LinearMap.comp_id]⟩

theorem symm (h : Related F G p q) : Related F G q p := by
  obtain ⟨B, hB, e⟩ := h
  obtain ⟨C, hC, hBC, -⟩ := hB.exists_inverse
  exact ⟨C, hC, by rw [e, LinearMap.comp_assoc, ← realMap_mul, hBC, realMap_one,
    LinearMap.comp_id]⟩

theorem trans (h : Related F G p q) (h' : Related F G q r) : Related F G p r := by
  obtain ⟨B, hB, e⟩ := h
  obtain ⟨C, hC, e'⟩ := h'
  exact ⟨C * B, hC.mul hB, by rw [e, e', realMap_mul, ← LinearMap.comp_assoc]⟩

theorem left_mul (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (h : Related F G p q) : Related F G (γ * p.1, p.2) (γ * q.1, q.2) := by
  obtain ⟨B, hB, e⟩ := h
  refine ⟨B, hB, ?_⟩
  simp only [linearOf_mul, LinearMap.comp_assoc]
  rw [e, LinearMap.comp_assoc]

end Related

variable (hD : IsDevelopment isOrientedIdeal.1 F S G)
  (hp : ∀ t a b, minkowskiPairing (F.vec t a) (F.vec t b) =
    Octahedron.octPairing (strands t a) (strands t b))
include hD hp

/-- Translates through one point are related. -/
theorem related_of_point {g g' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ S.Γ) (hg' : g' ∈ S.Γ) {t t' : Bool × Fin 4} {x y : OpenTruncated}
    (h : g (G t (straighten (F.isDecoration t) x)) =
      g' (G t' (straighten (F.isDecoration t') y))) :
    Related F G (g, t) (g', t') := by
  have hchain : ∀ p q, Relation.EqvGen (OpenStep triangulation) p q → ∃ k ∈ S.Γ,
      k (G p.1 (straighten (F.isDecoration p.1) p.2)) =
        G q.1 (straighten (F.isDecoration q.1) q.2) ∧ Related F G (k, p.1) (1, q.1) := by
    intro p q hpq
    induction hpq with
    | rel p q h =>
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      obtain ⟨γ, hγ, hfr, hγx⟩ := exists_crossing_frame hD hp f
      obtain ⟨pt, px⟩ := p
      obtain ⟨qt, qx⟩ := q
      subst h1 h3 h4
      exact ⟨γ, hγ, hγx _ h2, crossingMatrix f, crossingMatrix_isometry f, by
        rw [linearOf_one, LinearMap.id_comp]; exact hfr⟩
    | refl => exact ⟨1, S.Γ.one_mem, rfl, Related.refl⟩
    | symm p q _ ih =>
      obtain ⟨k, hk, hkx, hr⟩ := ih
      refine ⟨k⁻¹, S.Γ.inv_mem hk, by rw [← hkx, IsometryEquiv.inv_apply_self], ?_⟩
      simpa using (hr.left_mul k⁻¹).symm
    | trans p q r _ _ ih ih' =>
      obtain ⟨k, hk, hkx, hr⟩ := ih
      obtain ⟨l, hl, hlx, hr'⟩ := ih'
      refine ⟨l * k, S.Γ.mul_mem hl hk, by rw [IsometryEquiv.mul_apply, hkx, hlx], ?_⟩
      exact Related.trans (by simpa using hr.left_mul l) hr'
  have hG := hD.isPlacement
  have heq : interiorPoint isOrientedIdeal.1 t x = interiorPoint isOrientedIdeal.1 t' y := by
    rw [← hG, ← hG, ← S.proj_apply_of_mem hg, h, S.proj_apply_of_mem hg']
  obtain ⟨k, hk, hkx, hr⟩ := hchain _ _ ((interiorPoint_eq_iff _).1 heq)
  simp only at hkx
  have hkg : g = g' * k := by
    have h1 : (k⁻¹ * g'⁻¹ * g) (G t (straighten (F.isDecoration t) x)) =
        G t (straighten (F.isDecoration t) x) := by
      simp only [IsometryEquiv.mul_apply, h, IsometryEquiv.inv_apply_self]
      rw [← hkx, IsometryEquiv.inv_apply_self]
    have h2 := S.free _ (S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hk) (S.Γ.inv_mem hg')) hg) _ h1
    rwa [← _root_.mul_inv_rev, inv_mul_eq_one, eq_comm] at h2
  subst hkg
  simpa using hr.left_mul g'

/-- The translates related to a given one, or those not related to it, cover an open set. -/
theorem isOpen_related (b : (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) × (Bool × Fin 4))
    (P : Prop) :
    IsOpen {Y : Hyperbolic.UpperHalfSpace | ∃ g ∈ S.Γ, ∃ t x,
      g (G t (straighten (F.isDecoration t) x)) = Y ∧ (Related F G (g, t) b ↔ P)} := by
  set A := {Y : Hyperbolic.UpperHalfSpace | ∃ g ∈ S.Γ, ∃ t x,
    g (G t (straighten (F.isDecoration t) x)) = Y ∧ (Related F G (g, t) b ↔ P)}
  have hG := hD.isPlacement
  have hcov := S.proj_isQuotientCoveringMap
  refine isOpen_iff_mem_nhds.2 fun Y hY => ?_
  obtain ⟨e, hYe, he⟩ := hcov.isCoveringMap.isLocalHomeomorph Y
  have hW : IsOpen (S.proj '' (A ∩ e.source)) := by
    refine (isOpen_iff_interiorPoint isOrientedIdeal.1).2 fun t => ?_
    have e' : interiorPoint isOrientedIdeal.1 t ⁻¹' (S.proj '' (A ∩ e.source)) =
        ⋃ g ∈ {g | g ∈ S.Γ ∧ (Related F G (g, t) b ↔ P)},
          (fun x => g (G t (straighten (F.isDecoration t) x))) ⁻¹' e.source := by
      ext x
      simp only [mem_preimage, mem_image, mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨Z, ⟨⟨g, hg, t', x', hZ, hP⟩, hZe⟩, hZx⟩
        obtain ⟨k, hk⟩ := hcov.apply_eq_iff_mem_orbit.1 (hZx.trans (hG t x).symm)
        have hk' : k.1 (G t (straighten (F.isDecoration t) x)) = Z := hk
        have hr := related_of_point hD hp k.2 hg (x := x) (y := x') (by rw [hk', hZ])
        refine ⟨k.1, ⟨k.2, Iff.trans ⟨hr.symm.trans, hr.trans⟩ hP⟩, hk' ▸ hZe⟩
      · rintro ⟨g, ⟨hg, hP⟩, hge⟩
        exact ⟨_, ⟨⟨g, hg, t, x, rfl, hP⟩, hge⟩, by rw [S.proj_apply_of_mem hg, hG]⟩
    rw [e']
    exact isOpen_biUnion fun g _ => e.open_source.preimage
      (g.continuous.comp ((G t).continuous.comp (continuous_straighten _)))
  have hA : A ∩ e.source = e.source ∩ S.proj ⁻¹' (S.proj '' (A ∩ e.source)) := by
    ext Z
    refine ⟨fun h => ⟨h.2, mem_image_of_mem _ h⟩, fun ⟨hZ, Z', hZ', hZZ⟩ => ?_⟩
    rw [he] at hZZ
    rw [← e.injOn hZ'.2 hZ hZZ]
    exact hZ'
  have hopen : IsOpen (A ∩ e.source) := by
    rw [hA]
    exact e.open_source.inter (hW.preimage hcov.continuous)
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨hY, hYe⟩) inter_subset_left

omit hD hp in
/-- Every point of hyperbolic space lies in a translate of a straightened tetrahedron. -/
theorem exists_translate (hG : IsPlacement isOrientedIdeal.1 F S G)
    (Y : Hyperbolic.UpperHalfSpace) :
    ∃ g ∈ S.Γ, ∃ t x, g (G t (straighten (F.isDecoration t) x)) = Y := by
  obtain ⟨t, x, h⟩ := exists_interiorPoint_eq isOrientedIdeal.1 (S.proj Y)
  obtain ⟨k, hk⟩ :=
    S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (h.symm.trans (hG t x).symm)
  exact ⟨k.1, k.2, t, x, hk⟩

/-- **Any two translated frames differ by an integral isometry.** -/
theorem related {g g' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hg : g ∈ S.Γ)
    (hg' : g' ∈ S.Γ) (t t' : Bool × Fin 4) : Related F G (g, t) (g', t') := by
  by_contra hne
  set A := fun Q : Prop => {Y : Hyperbolic.UpperHalfSpace | ∃ k ∈ S.Γ, ∃ u x,
    k (G u (straighten (F.isDecoration u) x)) = Y ∧ (Related F G (k, u) (g', t') ↔ Q)}
  have hcover : (univ : Set Hyperbolic.UpperHalfSpace) ⊆ A True ∪ A False := fun Y _ => by
    obtain ⟨k, hk, u, x, h⟩ := exists_translate hD.isPlacement Y
    by_cases hR : Related F G (k, u) (g', t')
    · exact Or.inl ⟨k, hk, u, x, h, iff_true_intro hR⟩
    · exact Or.inr ⟨k, hk, u, x, h, iff_false_intro hR⟩
  obtain ⟨Y, -, ⟨g₁, hg₁, t₁, x₁, h₁, o₁⟩, g₂, hg₂, t₂, x₂, h₂, o₂⟩ :=
    isPreconnected_univ _ _ (isOpen_related hD hp (g', t') True)
      (isOpen_related hD hp (g', t') False) hcover
      ⟨_, trivial, g', hg', t', middle, rfl, iff_true_intro Related.refl⟩
      ⟨_, trivial, g, hg, t, middle, rfl, iff_false_intro hne⟩
  exact o₂.1 ((related_of_point hD hp hg₂ hg₁ (h₂.trans h₁.symm)).trans (o₁.2 trivial))

omit hp in
/-- A placed null vector points to the future. -/
theorem placedVector_zero_pos {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ S.Γ) (t : Bool × Fin 4) (a : Fin 4) :
    0 < linearOf g (linearOf (G t) (F.vec t a)) 0 := by
  obtain ⟨A, hA⟩ : g * G t ∈ moebius.range :=
    (mul_mem_orientationPreserving_iff _ _).2 (iff_of_true (hD.group_le hg) (hD.mem t))
  rw [← LinearMap.comp_apply, ← linearOf_mul, ← hA, linearOf_moebius, FittedDecoration.vec,
    map_smul]
  obtain ⟨κ, hκ, e⟩ :=
    exists_smul_nullVector A (GluedTetrahedra.idealVertices ((1 + Complex.I) / 2) a)
  rw [e]
  exact mul_pos (F.scale_pos t a) (mul_pos hκ (nullVector_zero_pos _))

/-- **The coordinates of a vertex of a translate in a translated frame** are integers, those of a
null vector of positive height. -/
theorem exists_coord {g g' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ S.Γ) (hg' : g' ∈ S.Γ) (t t' : Bool × Fin 4) (a : Fin 4) :
    ∃ z : Fin 4 → ℤ, intPairing z z = 0 ∧ 0 < z 0 ∧
      linearOf g (frame F G t fun i => (z i : ℝ)) = linearOf g' (linearOf (G t') (F.vec t' a)) := by
  obtain ⟨B, hB, e⟩ := related hD hp hg' hg t' t
  have hz : linearOf g (frame F G t fun i => ((B *ᵥ intVertex (label t' a)) i : ℝ)) =
      linearOf g' (linearOf (G t') (F.vec t' a)) := by
    rw [← realMap_intCast, ← frame_axisVector F G t' a, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      ← e]
    rfl
  refine ⟨B *ᵥ intVertex (label t' a), ?_, ?_, hz⟩
  · have h := minkowskiPairing_realMap hB (axisVector (label t' a)) (axisVector (label t' a))
    rw [minkowskiPairing_axis_label,
      show realMap B (axisVector (label t' a)) = _ from realMap_intCast _ _,
      minkowskiPairing_intCast] at h
    simp only [Octahedron.octPairing, if_true, mul_zero] at h
    exact_mod_cast h
  · set z := B *ᵥ intVertex (label t' a)
    set u := linearOf g (frame F G t fun i => (z i : ℝ))
    set c := linearOf g (frame F G t ![1, 0, 0, 0])
    have hc : minkowskiPairing c c = 1 / 2 := by
      rw [minkowskiPairing_linearOf, minkowskiPairing_frame hp]
      simp [minkowskiPairing]
    have hc0 : 0 < c 0 := by
      have e0 : (![1, 0, 0, 0] : Fin 4 → ℝ) = (1 / 2 : ℝ) • (axisVector 0 + axisVector 3) := by
        funext i
        have e3 : ∀ i, intVertex 0 i + intVertex 3 i = ![2, 0, 0, 0] i := by decide
        simp only [Pi.smul_apply, Pi.add_apply, axisVector, smul_eq_mul, ← Int.cast_add, e3]
        fin_cases i <;> norm_num
      have hl : ∀ (t : Bool × Fin 4), label t 0 = 0 ∧ label t 3 = 3 := by decide +kernel
      have h0 := placedVector_zero_pos hD hg t 0
      have h3 := placedVector_zero_pos hD hg t 3
      simp only [c, e0, map_smul, map_add, ← (hl t).1, ← (hl t).2, frame_axisVector, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      linarith
    have hu : minkowskiPairing u u = 0 := by
      rw [hz, minkowskiPairing_linearOf, minkowskiPairing_linearOf, hp]
      simp [Octahedron.octPairing]
    have hu0 : 0 < u 0 := hz.symm ▸ placedVector_zero_pos hD hg' t' a
    have hpos : 0 < minkowskiPairing u c := by
      simp only [minkowskiPairing] at hc hu ⊢
      by_contra hneg
      have h1 : u 0 * c 0 ≤ u 1 * c 1 + u 2 * c 2 + u 3 * c 3 := by linarith
      have h2 : (u 0 * c 0) ^ 2 = (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) *
          (c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) + 1 / 2 * u 0 ^ 2 := by
        have h3 : u 0 ^ 2 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by linarith
        have h4 : c 0 ^ 2 = c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + 1 / 2 := by linarith
        rw [mul_pow, h4, h3]
        ring
      nlinarith [sq_nonneg (u 1 * c 2 - u 2 * c 1), sq_nonneg (u 1 * c 3 - u 3 * c 1),
        sq_nonneg (u 2 * c 3 - u 3 * c 2), mul_pos hu0 hu0,
        pow_le_pow_left₀ (mul_pos hu0 hc0).le h1 2]
    rw [minkowskiPairing_linearOf, minkowskiPairing_frame hp] at hpos
    have : (0 : ℝ) < z 0 := by
      simpa [minkowskiPairing] using hpos
    exact_mod_cast this

/-- The tetrahedra of one layer have one translated frame. -/
theorem exists_sameFrame (l : Bool) (k : Fin 4) :
    ∃ γ ∈ S.Γ, linearOf γ ∘ₗ frame F G (l, k) = frame F G (l, 0) := by
  have key : ∀ f : Fin 16, crossingMatrix f = 1 → ∃ γ ∈ S.Γ,
      linearOf γ ∘ₗ frame F G (pairing (f, false)).1 = frame F G (pairing (f, true)).1 := fun f hf => by
    obtain ⟨γ, hγ, e, -⟩ := exists_crossing_frame hD hp f
    exact ⟨γ, hγ, by rw [e, hf, realMap_one, LinearMap.comp_id]⟩
  have flip : ∀ {t u : Bool × Fin 4}, (∃ γ ∈ S.Γ, linearOf γ ∘ₗ frame F G t = frame F G u) →
      ∃ γ ∈ S.Γ, linearOf γ ∘ₗ frame F G u = frame F G t := by
    rintro t u ⟨γ, hγ, e⟩
    exact ⟨γ⁻¹, S.Γ.inv_mem hγ, by
      rw [← e, ← LinearMap.comp_assoc, ← linearOf_mul, inv_mul_cancel, linearOf_one,
        LinearMap.id_comp]⟩
  have comp : ∀ {t u w : Bool × Fin 4}, (∃ γ ∈ S.Γ, linearOf γ ∘ₗ frame F G t = frame F G u) →
      (∃ γ ∈ S.Γ, linearOf γ ∘ₗ frame F G u = frame F G w) →
      ∃ γ ∈ S.Γ, linearOf γ ∘ₗ frame F G t = frame F G w := by
    rintro t u w ⟨γ, hγ, e⟩ ⟨δ, hδ, e'⟩
    exact ⟨δ * γ, S.Γ.mul_mem hδ hγ, by rw [linearOf_mul, LinearMap.comp_assoc, e, e']⟩
  cases l <;> fin_cases k
  · exact ⟨1, S.Γ.one_mem, by rw [linearOf_one, LinearMap.id_comp]; rfl⟩
  · exact flip (key 2 rfl)
  · exact comp (flip (key 5 rfl)) (flip (key 2 rfl))
  · exact flip (key 1 rfl)
  · exact ⟨1, S.Γ.one_mem, by rw [linearOf_one, LinearMap.id_comp]; rfl⟩
  · exact flip (key 11 rfl)
  · exact comp (flip (key 14 rfl)) (flip (key 11 rfl))
  · exact flip (key 12 rfl)

omit hD hp in
/-- An integral null vector of positive height has height at least one, and height one only at
the vertices of the standard octahedron. -/
theorem eq_intVertex_of_height_one {z : Fin 4 → ℤ} (h : intPairing z z = 0) (h0 : z 0 = 1) :
    ∃ n, z = intVertex n := by
  simp only [intPairing, h0] at h
  have b1 : -1 ≤ z 1 ∧ z 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  have b2 : -1 ≤ z 2 ∧ z 2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (z 1), sq_nonneg (z 3)]
  have b3 : -1 ≤ z 3 ∧ z 3 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
  obtain ⟨b1, b1'⟩ := b1
  obtain ⟨b2, b2'⟩ := b2
  obtain ⟨b3, b3'⟩ := b3
  have e : z = ![1, z 1, z 2, z 3] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [e]
  interval_cases hx : z 1 <;> interval_cases hy : z 2 <;> interval_cases hw : z 3 <;>
    first | (exfalso; omega) | decide

end FundamentalShadowLink.OneComponent

end
