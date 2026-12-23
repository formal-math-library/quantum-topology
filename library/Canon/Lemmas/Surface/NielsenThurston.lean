/-
General properties of the Nielsen–Thurston types of mapping classes.
-/
import Canon.Surface.NielsenThurston
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusType
import Mathlib.Topology.Separation.Connected

/-!
# Properties of periodic, reducible and pseudo-Anosov mapping classes

General facts on the types of `Canon.Surface.NielsenThurston`, valid for every oriented smooth
manifold with marked points.

* Periodicity can be read on any representative (`Surface.Mod.isPeriodic_mk_iff`); classes of
  finite order are periodic, and on a manifold without boundary the periodic classes are exactly
  those of finite order (`Surface.Mod.isPeriodic_iff_isOfFinOrder`).
* The three types are invariant under conjugation and under passing to the inverse.
* A power of a periodic class is periodic and a power of a reducible class is reducible, so a
  class with a pseudo-Anosov power is pseudo-Anosov.
* The identity is not pseudo-Anosov, nor is any class of finite order.
* Systems of essential curves: a system is non-empty and lies in the open part of the manifold;
  a system which is a single simple closed curve consists of that curve, which is then
  essential; conversely finitely many disjoint essential curves form a system.

## The torus

For an integer matrix `A` of determinant `1`, the mapping class of the diffeomorphism
`(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)` of the torus `Circle × Circle` is

* periodic when `|tr A| < 2`: the twelfth power of `A` is the identity;
* reducible when `|tr A| = 2`: `A` has a primitive integer eigenvector `(p, q)`, and the curve
  `z ↦ (z ^ p, z ^ q)` is mapped onto itself;
* pseudo-Anosov when `|tr A| > 2`: no representative has a power homotopic to the identity, and
  no representative preserves a family of disjoint curves which are not null-homotopic.

So the class is pseudo-Anosov exactly when `2 < |tr A|`
(`Torus.isPseudoAnosov_mk_monomialHomeo_iff`, `Torus.isPseudoAnosov_modHom_iff`).

The linear diffeomorphisms fix the point `(1, 1)`, so they also give classes of the torus with
that point marked (`Torus.slDiffeo_mem_diffeoGroup_one`).  Whatever the marked points, the class
is periodic when `|tr A| < 2` and is not periodic when no positive power of `A` is the identity
(`Torus.isPeriodic_mk_slDiffeo_of_abs_trace_lt_two`, `Torus.not_isPeriodic_mk_slDiffeo`).
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

section Isotopy

variable {G G' : Subgroup (S ≃ₜ S)} {f g : S ≃ₜ S}

/-- A smooth isotopy through a group is a smooth isotopy through every larger group. -/
theorem SmoothIsotopicThrough.mono (h : SmoothIsotopicThrough I G f g) (hG : G ≤ G') :
    SmoothIsotopicThrough I G' f g := by
  obtain ⟨F, hF, hs, h0, h1⟩ := h
  exact ⟨F, fun t => hG (hF t), hs, h0, h1⟩

/-- Smooth isotopies through a group can be raised to a power stage by stage. -/
theorem SmoothIsotopicThrough.pow (h : SmoothIsotopicThrough I G f g) (k : ℕ) :
    SmoothIsotopicThrough I G (f ^ k) (g ^ k) := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  induction k with
  | zero =>
    exact ⟨fun _ => 1, fun _ => one_mem G, contMDiff_snd, by simp, by simp⟩
  | succ k ih =>
    have h' : SmoothIsotopicThrough I G (F 0) (F 1) := ⟨F, hF, hs, rfl, rfl⟩
    have h2 := ih.mul h'
    simpa [pow_succ] using h2

end Isotopy

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Set S}

/-- The diffeomorphisms fixing the boundary pointwise are among the orientation-preserving
diffeomorphisms that preserve the marked points. -/
theorem diffeoGroup_le :
    diffeoGroup o P ≤ orientationPreserving o ⊓ Homeomorph.preserving P :=
  fun _ hf => ⟨hf.1.1, hf.2⟩

/-- On a manifold without boundary the condition of fixing the boundary is empty. -/
theorem diffeoGroup_eq_of_boundaryless [BoundarylessManifold I S] :
    diffeoGroup o P = orientationPreserving o ⊓ Homeomorph.preserving P := by
  refine le_antisymm diffeoGroup_le fun f hf => ⟨⟨hf.1, fun x hx => ?_⟩, hf.2⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (Set.notMem_empty x)

/-- A member of the diffeomorphism group maps the interior of the manifold off the marked points
onto itself. -/
theorem image_interior_diff_of_mem_diffeoGroup {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P) :
    f '' (I.interior S \ P) = I.interior S \ P := by
  have hb : f '' I.boundary S = I.boundary S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hf.1.2 y hy]
    · intro hx
      exact ⟨x, hx, hf.1.2 x hx⟩
  have hP : f '' P = P := hf.2
  rw [Set.image_sdiff f.injective, hP, ← ModelWithCorners.compl_boundary,
    Set.image_compl_eq f.bijective, hb]

namespace Mod

/-- Periodicity of a mapping class can be tested on any of its representatives. -/
theorem isPeriodic_mk_iff (f : diffeoGroup o P) :
    IsPeriodic (QuotientGroup.mk f : Mod o P) ↔ ∃ k : ℕ, k ≠ 0 ∧
      SmoothIsotopicThrough I (orientationPreserving o ⊓ Homeomorph.preserving P)
        ((f : S ≃ₜ S) ^ k) 1 := by
  constructor
  · rintro ⟨f', hf', k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    have h1 : SmoothIsotopicThrough I (diffeoGroup o P) (f : S ≃ₜ S) f' :=
      Mod.mk_eq_mk_iff.1 hf'.symm
    have h2 := (h1.pow k).mono (diffeoGroup_le (o := o) (P := P))
    have hmem : (f' : S ≃ₜ S) ^ k ∈ diffeoGroup o P := pow_mem f'.2 k
    exact h2.trans h (contMDiff_symm_of_mem_diffeoGroup hmem)
  · rintro ⟨k, hk, h⟩
    exact ⟨f, rfl, k, hk, h⟩

/-- The identity mapping class is periodic. -/
theorem isPeriodic_one : IsPeriodic (1 : Mod o P) :=
  ⟨1, rfl, 1, one_ne_zero, by
    simpa using SmoothIsotopicThrough.refl (I := I) (one_mem _) contMDiff_id⟩

/-- A mapping class of finite order is periodic. -/
theorem isPeriodic_of_isOfFinOrder {φ : Mod o P} (h : IsOfFinOrder φ) : IsPeriodic φ := by
  obtain ⟨k, hk, hφ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine ⟨f, rfl, k, hk.ne', ?_⟩
  have h1 : (QuotientGroup.mk (f ^ k) : Mod o P) = QuotientGroup.mk 1 := by
    rw [QuotientGroup.mk_pow, hφ, QuotientGroup.mk_one]
  have h2 := Mod.mk_eq_mk_iff.1 h1
  simpa using h2.mono (diffeoGroup_le (o := o) (P := P))

/-- On a manifold without boundary, a mapping class is periodic exactly when it has finite order
in the mapping class group: some positive power of it is the identity class. -/
theorem isPeriodic_iff_isOfFinOrder [BoundarylessManifold I S] {φ : Mod o P} :
    IsPeriodic φ ↔ IsOfFinOrder φ := by
  refine ⟨?_, isPeriodic_of_isOfFinOrder⟩
  rintro ⟨f, rfl, k, hk, h⟩
  rw [← diffeoGroup_eq_of_boundaryless] at h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, ?_⟩
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one]
  exact Mod.mk_eq_mk_iff.2 (by simpa using h)

/-- A conjugate of a periodic mapping class is periodic. -/
theorem IsPeriodic.conj {φ : Mod o P} (h : IsPeriodic φ) (ψ : Mod o P) :
    IsPeriodic (ψ * φ * ψ⁻¹) := by
  obtain ⟨f, rfl, k, hk, hf⟩ := h
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ψ
  refine ⟨g * f * g⁻¹, rfl, k, hk, ?_⟩
  have hg : SmoothIsotopicThrough I (orientationPreserving o ⊓ Homeomorph.preserving P)
      (g : S ≃ₜ S) g :=
    SmoothIsotopicThrough.refl (diffeoGroup_le g.2) (contMDiff_of_mem_diffeoGroup g.2)
  have hg' : SmoothIsotopicThrough I (orientationPreserving o ⊓ Homeomorph.preserving P)
      ((g : S ≃ₜ S))⁻¹ ((g : S ≃ₜ S))⁻¹ :=
    SmoothIsotopicThrough.refl (inv_mem (diffeoGroup_le g.2))
      (contMDiff_symm_of_mem_diffeoGroup g.2)
  have h3 := (hg.mul hf).mul hg'
  have e : ((g * f * g⁻¹ : diffeoGroup o P) : S ≃ₜ S) ^ k =
      (g : S ≃ₜ S) * (f : S ≃ₜ S) ^ k * ((g : S ≃ₜ S))⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, conj_pow]
  rw [e]
  simpa using h3

/-- The inverse of a periodic mapping class is periodic. -/
theorem IsPeriodic.inv {φ : Mod o P} (h : IsPeriodic φ) : IsPeriodic φ⁻¹ := by
  obtain ⟨f, rfl, k, hk, hf⟩ := h
  refine ⟨f⁻¹, rfl, k, hk, ?_⟩
  have hmem : (f : S ≃ₜ S) ^ k ∈ diffeoGroup o P := pow_mem f.2 k
  have h1 : SmoothIsotopicThrough I (orientationPreserving o ⊓ Homeomorph.preserving P)
      ((f : S ≃ₜ S) ^ k)⁻¹ ((f : S ≃ₜ S) ^ k)⁻¹ :=
    SmoothIsotopicThrough.refl (inv_mem (diffeoGroup_le hmem))
      (contMDiff_symm_of_mem_diffeoGroup hmem)
  have h2 := (hf.mul h1).symm
  have e : ((f⁻¹ : diffeoGroup o P) : S ≃ₜ S) ^ k = ((f : S ≃ₜ S) ^ k)⁻¹ := by
    rw [Subgroup.coe_inv, inv_pow]
  rw [e]
  simpa using h2

/-- Every power of a periodic mapping class is periodic. -/
theorem IsPeriodic.pow {φ : Mod o P} (h : IsPeriodic φ) (m : ℕ) : IsPeriodic (φ ^ m) := by
  obtain ⟨f, rfl, k, hk, hf⟩ := h
  refine ⟨f ^ m, rfl, k, hk, ?_⟩
  have h1 := hf.pow m
  have e : ((f ^ m : diffeoGroup o P) : S ≃ₜ S) ^ k = ((f : S ≃ₜ S) ^ k) ^ m := by
    rw [Subgroup.coe_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [e]
  simpa using h1

end Mod

/-- A member of the diffeomorphism group carries systems of essential curves to systems of
essential curves. -/
theorem IsEssentialCurveSystem.image {C : Set S} (hC : IsEssentialCurveSystem I P C)
    {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P) : IsEssentialCurveSystem I P (f '' C) := by
  obtain ⟨n, c, hc, hd, rfl, hne⟩ := hC
  have hU : ∀ x, x ∈ I.interior S \ P ↔ f x ∈ I.interior S \ P := by
    intro x
    have h := image_interior_diff_of_mem_diffeoGroup hf
    constructor
    · intro hx
      rw [← h]
      exact Set.mem_image_of_mem f hx
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [← f.injective hyx]
  set e : ↥(I.interior S \ P) ≃ₜ ↥(I.interior S \ P) := f.subtype hU with he
  have hval : ∀ s : Set ↥(I.interior S \ P),
      f '' (Subtype.val '' s) = Subtype.val '' (e '' s) := by
    intro s
    rw [← Set.image_comp, ← Set.image_comp]
    rfl
  refine ⟨n, fun i => e '' c i, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_, hne.image f⟩
  · exact CurveSystem.isSimpleClosedCurve_image_homeomorph (hc i).1 e
  · rw [CurveSystem.isContractibleCurve_image_homeomorph_iff]
    exact (hc i).2.1
  · rw [EssentialCurve.isPeripheralLoop_image_homeomorph_iff]
    exact (hc i).2.2
  · intro i j hij
    exact (Set.disjoint_image_iff e.injective).2 (hd hij)
  · rw [Set.image_iUnion]
    exact Set.iUnion_congr fun i => hval (c i)

omit [IsManifold I ∞ S] in
/-- A system of essential curves is not empty. -/
theorem IsEssentialCurveSystem.nonempty {C : Set S} (hC : IsEssentialCurveSystem I P C) :
    C.Nonempty := by
  obtain ⟨n, c, -, -, -, hne⟩ := hC
  exact hne

omit [IsManifold I ∞ S] in
/-- The empty set is not a system of essential curves. -/
theorem not_isEssentialCurveSystem_empty : ¬ IsEssentialCurveSystem I P (∅ : Set S) :=
  fun h => Set.not_nonempty_empty h.nonempty

omit [IsManifold I ∞ S] in
/-- A system of essential curves avoids the boundary and the marked points. -/
theorem IsEssentialCurveSystem.subset {C : Set S} (hC : IsEssentialCurveSystem I P C) :
    C ⊆ I.interior S \ P := by
  obtain ⟨n, c, -, -, rfl, -⟩ := hC
  intro x hx
  obtain ⟨i, y, -, rfl⟩ := Set.mem_iUnion.1 hx
  exact y.2

omit [IsManifold I ∞ S] in
/-- A system of essential curves which is a simple closed curve consists of that curve alone, so
the curve is neither contractible nor peripheral in the open part of the manifold. -/
theorem IsEssentialCurveSystem.essential_of_isSimpleClosedCurve {C : Set S}
    (h : IsEssentialCurveSystem I P C) (hC : IsSimpleClosedCurve C) :
    ¬ IsContractibleCurve (Subtype.val ⁻¹' C : Set ↥(I.interior S \ P)) ∧
      ¬ IsPeripheralLoop (Subtype.val ⁻¹' C : Set ↥(I.interior S \ P)) := by
  obtain ⟨n, c, hc, -, rfl, hne⟩ := h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
  have h1 : IsSimpleClosedCurve (Subtype.val '' c i) :=
    (EssentialCurve.isSimpleClosedCurve_image_val_iff (c i)).2 (hc i).1
  have h2 : Subtype.val '' c i = ⋃ j, Subtype.val '' c j :=
    Annulus.eq_of_subset hC h1 (Set.subset_iUnion (fun j => Subtype.val '' c j) i)
  have h3 : (Subtype.val ⁻¹' (⋃ j, Subtype.val '' c j) : Set ↥(I.interior S \ P)) = c i := by
    rw [← h2, Set.preimage_image_eq _ Subtype.val_injective]
  rw [h3]
  exact (hc i).2

omit [IsManifold I ∞ S] in
/-- A connected system of essential curves of a Hausdorff manifold is a simple closed curve. -/
theorem IsEssentialCurveSystem.isSimpleClosedCurve_of_isPreconnected [T2Space S] {C : Set S}
    (h : IsEssentialCurveSystem I P C) (hconn : IsPreconnected C) : IsSimpleClosedCurve C := by
  obtain ⟨n, c, hc, hd, rfl, hne⟩ := h
  refine EssentialCurve.isSimpleClosedCurve_of_isPreconnected_iUnion
    (fun i => (EssentialCurve.isSimpleClosedCurve_image_val_iff (c i)).2 (hc i).1) ?_ hconn hne
  intro i j hij
  exact (Set.disjoint_image_iff Subtype.val_injective).2 (hd hij)

omit [IsManifold I ∞ S] in
/-- Finitely many pairwise disjoint curves, at least one, each of them an essential simple
closed curve of the open part of the manifold, form a system of essential curves. -/
theorem isEssentialCurveSystem_iUnion {n : ℕ} (hn : n ≠ 0) (C : Fin n → Set S)
    (hC : ∀ i, IsSimpleClosedCurve (Subtype.val ⁻¹' C i : Set ↥(I.interior S \ P)) ∧
      ¬ IsContractibleCurve (Subtype.val ⁻¹' C i : Set ↥(I.interior S \ P)) ∧
      ¬ IsPeripheralLoop (Subtype.val ⁻¹' C i : Set ↥(I.interior S \ P)))
    (hCU : ∀ i, C i ⊆ I.interior S \ P) (hd : Pairwise (Function.onFun Disjoint C)) :
    IsEssentialCurveSystem I P (⋃ i, C i) := by
  refine ⟨n, fun i => Subtype.val ⁻¹' C i, hC, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hd hij).preimage _
  · exact Set.iUnion_congr fun i => (EssentialCurve.image_val_preimage (hCU i)).symm
  · obtain ⟨γ, -, hr⟩ := (hC ⟨0, Nat.pos_of_ne_zero hn⟩).1
    have hx : (γ 1 : S) ∈ C ⟨0, Nat.pos_of_ne_zero hn⟩ := by
      have : γ 1 ∈ (Subtype.val ⁻¹' C ⟨0, Nat.pos_of_ne_zero hn⟩ : Set ↥(I.interior S \ P)) :=
        hr ▸ Set.mem_range_self 1
      exact this
    exact ⟨_, Set.mem_iUnion.2 ⟨_, hx⟩⟩

omit [IsManifold I ∞ S] in
/-- A single essential simple closed curve of the open part of the manifold is a system of
essential curves. -/
theorem isEssentialCurveSystem_of_essential {C : Set S} (hCU : C ⊆ I.interior S \ P)
    (hC : IsSimpleClosedCurve (Subtype.val ⁻¹' C : Set ↥(I.interior S \ P)) ∧
      ¬ IsContractibleCurve (Subtype.val ⁻¹' C : Set ↥(I.interior S \ P)) ∧
      ¬ IsPeripheralLoop (Subtype.val ⁻¹' C : Set ↥(I.interior S \ P))) :
    IsEssentialCurveSystem I P C := by
  have h := isEssentialCurveSystem_iUnion (I := I) (P := P) (n := 1) one_ne_zero (fun _ => C)
    (fun _ => hC) (fun _ => hCU) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  rwa [Set.iUnion_const] at h

namespace Mod

/-- A conjugate of a reducible mapping class is reducible. -/
theorem IsReducible.conj {φ : Mod o P} (h : IsReducible φ) (ψ : Mod o P) :
    IsReducible (ψ * φ * ψ⁻¹) := by
  obtain ⟨f, rfl, C, hC, hfC⟩ := h
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ψ
  refine ⟨g * f * g⁻¹, rfl, (g : S ≃ₜ S) '' C, hC.image g.2, ?_⟩
  have e : (((g * f * g⁻¹ : diffeoGroup o P) : S ≃ₜ S) : S → S) =
      (g : S ≃ₜ S) ∘ (f : S ≃ₜ S) ∘ ((g : S ≃ₜ S)).symm := rfl
  rw [e, Set.image_comp, Set.image_comp, ← Set.image_comp _ (g : S ≃ₜ S) C,
    Homeomorph.symm_comp_self, Set.image_id, hfC]

/-- The inverse of a reducible mapping class is reducible. -/
theorem IsReducible.inv {φ : Mod o P} (h : IsReducible φ) : IsReducible φ⁻¹ := by
  obtain ⟨f, rfl, C, hC, hfC⟩ := h
  refine ⟨f⁻¹, rfl, C, hC, ?_⟩
  have e : (((f⁻¹ : diffeoGroup o P) : S ≃ₜ S) : S → S) = ((f : S ≃ₜ S)).symm := rfl
  rw [e]
  conv_lhs => rw [← hfC]
  rw [← Set.image_comp, Homeomorph.symm_comp_self, Set.image_id]

/-- Every power of a reducible mapping class is reducible. -/
theorem IsReducible.pow {φ : Mod o P} (h : IsReducible φ) (m : ℕ) : IsReducible (φ ^ m) := by
  obtain ⟨f, rfl, C, hC, hfC⟩ := h
  refine ⟨f ^ m, rfl, C, hC, ?_⟩
  induction m with
  | zero => exact Set.image_id C
  | succ m ih =>
    have e : (((f ^ (m + 1) : diffeoGroup o P) : S ≃ₜ S) : S → S) =
        ((f ^ m : diffeoGroup o P) : S ≃ₜ S) ∘ (f : S ≃ₜ S) := by
      rw [pow_succ]
      rfl
    rw [e, Set.image_comp, hfC, ih]

/-- The three Nielsen–Thurston types are invariant under conjugation: reducible classes. -/
theorem isReducible_conj_iff (φ ψ : Mod o P) : IsReducible (ψ * φ * ψ⁻¹) ↔ IsReducible φ := by
  refine ⟨fun h => ?_, fun h => h.conj ψ⟩
  have h2 := h.conj ψ⁻¹
  simpa [mul_assoc] using h2

/-- The three Nielsen–Thurston types are invariant under conjugation: periodic classes. -/
theorem isPeriodic_conj_iff (φ ψ : Mod o P) : IsPeriodic (ψ * φ * ψ⁻¹) ↔ IsPeriodic φ := by
  refine ⟨fun h => ?_, fun h => h.conj ψ⟩
  have h2 := h.conj ψ⁻¹
  simpa [mul_assoc] using h2

/-- The three Nielsen–Thurston types are invariant under conjugation: pseudo-Anosov classes. -/
theorem isPseudoAnosov_conj_iff (φ ψ : Mod o P) :
    IsPseudoAnosov (ψ * φ * ψ⁻¹) ↔ IsPseudoAnosov φ := by
  unfold IsPseudoAnosov
  rw [isReducible_conj_iff, isPeriodic_conj_iff]

/-- A mapping class is pseudo-Anosov exactly when its inverse is. -/
theorem isPseudoAnosov_inv_iff (φ : Mod o P) : IsPseudoAnosov φ⁻¹ ↔ IsPseudoAnosov φ := by
  have hr : IsReducible φ⁻¹ ↔ IsReducible φ :=
    ⟨fun h => by simpa using h.inv, fun h => h.inv⟩
  have hp : IsPeriodic φ⁻¹ ↔ IsPeriodic φ :=
    ⟨fun h => by simpa using h.inv, fun h => h.inv⟩
  unfold IsPseudoAnosov
  rw [hr, hp]

/-- A mapping class one of whose powers is pseudo-Anosov is pseudo-Anosov. -/
theorem IsPseudoAnosov.of_pow {φ : Mod o P} {m : ℕ} (h : IsPseudoAnosov (φ ^ m)) :
    IsPseudoAnosov φ :=
  ⟨h.1, h.2.1, h.2.2.1, fun hr => h.2.2.2.1 (hr.pow m), fun hp => h.2.2.2.2 (hp.pow m)⟩

/-- The identity mapping class is not pseudo-Anosov. -/
theorem not_isPseudoAnosov_one : ¬ IsPseudoAnosov (1 : Mod o P) :=
  fun h => h.2.2.2.2 isPeriodic_one

/-- A pseudo-Anosov mapping class has infinite order. -/
theorem IsPseudoAnosov.not_isOfFinOrder {φ : Mod o P} (h : IsPseudoAnosov φ) :
    ¬ IsOfFinOrder φ :=
  fun hfin => h.2.2.2.2 (isPeriodic_of_isOfFinOrder hfin)

/-- A pseudo-Anosov mapping class lives on a surface of finite type. -/
theorem IsPseudoAnosov.isOfType {φ : Mod o P} (h : IsPseudoAnosov φ) :
    ∃ g n p : ℕ, IsOfType S g n p :=
  h.1

/-- A pseudo-Anosov mapping class has finitely many marked points. -/
theorem IsPseudoAnosov.finite {φ : Mod o P} (h : IsPseudoAnosov φ) : P.Finite :=
  h.2.1

/-- The marked points of a pseudo-Anosov mapping class lie off the boundary. -/
theorem IsPseudoAnosov.subset_interior {φ : Mod o P} (h : IsPseudoAnosov φ) :
    P ⊆ I.interior S :=
  h.2.2.1

/-- A pseudo-Anosov mapping class is not reducible. -/
theorem IsPseudoAnosov.not_isReducible {φ : Mod o P} (h : IsPseudoAnosov φ) :
    ¬ IsReducible φ :=
  h.2.2.2.1

/-- A pseudo-Anosov mapping class is not periodic. -/
theorem IsPseudoAnosov.not_isPeriodic {φ : Mod o P} (h : IsPseudoAnosov φ) :
    ¬ IsPeriodic φ :=
  h.2.2.2.2

/-- A reducible mapping class is not pseudo-Anosov. -/
theorem IsReducible.not_isPseudoAnosov {φ : Mod o P} (h : IsReducible φ) :
    ¬ IsPseudoAnosov φ :=
  fun hp => hp.not_isReducible h

/-- A periodic mapping class is not pseudo-Anosov. -/
theorem IsPeriodic.not_isPseudoAnosov {φ : Mod o P} (h : IsPeriodic φ) :
    ¬ IsPseudoAnosov φ :=
  fun hp => hp.not_isPeriodic h

/-- With infinitely many marked points no mapping class is pseudo-Anosov. -/
theorem not_isPseudoAnosov_of_infinite (hP : P.Infinite) (φ : Mod o P) : ¬ IsPseudoAnosov φ :=
  fun h => hP h.finite

/-- With a marked point on the boundary no mapping class is pseudo-Anosov. -/
theorem not_isPseudoAnosov_of_not_subset_interior (hP : ¬ P ⊆ I.interior S) (φ : Mod o P) :
    ¬ IsPseudoAnosov φ :=
  fun h => hP h.subset_interior

/-- When every interior point is marked there is no room for a system of essential curves, so
no mapping class is reducible. -/
theorem not_isReducible_of_interior_subset (hP : I.interior S ⊆ P) (φ : Mod o P) :
    ¬ IsReducible φ := by
  rintro ⟨f, -, C, hC, -⟩
  obtain ⟨x, hx⟩ := hC.nonempty
  exact (hC.subset hx).2 (hP (hC.subset hx).1)

end Mod

end Surface

namespace Torus

open Surface

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- A mapping class of the torus all of whose representatives are homotopic to the linear map of
a matrix of determinant `1` and trace of absolute value greater than `2` is pseudo-Anosov. -/
theorem isPseudoAnosov_of_homotopic {φ : Mod o (∅ : Set (Circle × Circle))}
    {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hφ : ∀ f : diffeoGroup o (∅ : Set (Circle × Circle)),
      (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) = φ →
        ((f : Circle × Circle ≃ₜ Circle × Circle) :
          C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A))
    (hdet : A.det = 1) (htr : 2 < |A.trace|) : Mod.IsPseudoAnosov φ := by
  refine ⟨⟨1, 0, 0, Surface.isOfType_torus⟩, Set.finite_empty, Set.empty_subset _, ?_, ?_⟩
  · rintro ⟨f, hf, C, ⟨n, c, hc, hd, rfl, hne⟩, hfC⟩
    exact image_iUnion_ne_of_hyperbolic (hφ f hf) hdet htr c
      (fun i => ⟨(hc i).1, (hc i).2.1⟩) hd hne hfC
  · rintro ⟨f, hf, k, hk, hiso⟩
    exact not_smoothIsotopicThrough_pow_one (hφ f hf) hdet htr hk _ hiso

/-- With any set of marked points, a mapping class of the torus all of whose representatives are
homotopic to the linear map of a matrix of determinant `1` and trace of absolute value greater
than `2` is not periodic. -/
theorem not_isPeriodic_of_homotopic {P : Set (Circle × Circle)} {φ : Mod o P}
    {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hφ : ∀ f : diffeoGroup o P, (QuotientGroup.mk f : Mod o P) = φ →
      ((f : Circle × Circle ≃ₜ Circle × Circle) :
        C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A))
    (hdet : A.det = 1) (htr : 2 < |A.trace|) : ¬ Mod.IsPeriodic φ := by
  rintro ⟨f, hf, k, hk, hiso⟩
  exact not_smoothIsotopicThrough_pow_one (hφ f hf) hdet htr hk _ hiso

/-- The linear diffeomorphism of the torus attached to a matrix of `SL(2, ℤ)` also belongs to
the diffeomorphism group of the torus with every point marked. -/
theorem slDiffeo_mem_diffeoGroup_univ (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ∈
      diffeoGroup o (Set.univ : Set (Circle × Circle)) :=
  ⟨(slDiffeo o A).2.1, Set.image_univ_of_surjective (Homeomorph.surjective _)⟩

/-- The linear diffeomorphism of the torus attached to a matrix of `SL(2, ℤ)` fixes the point
`(1, 1)`, so it belongs to the diffeomorphism group of the torus with that point marked. -/
theorem slDiffeo_mem_diffeoGroup_one (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ∈
      diffeoGroup o ({(1, 1)} : Set (Circle × Circle)) := by
  refine ⟨(slDiffeo o A).2.1, ?_⟩
  change (slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) '' {(1, 1)} = {(1, 1)}
  rw [Set.image_singleton, slDiffeo_apply]
  simp

/-- Whatever the marked points, the class of the linear diffeomorphism of a matrix of
`SL(2, ℤ)` no positive power of which is the identity is not periodic: its powers are not even
homotopic to the identity. -/
theorem not_isPeriodic_mk_slDiffeo {P : Set (Circle × Circle)}
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hA : ∀ k : ℕ, k ≠ 0 → A ^ k ≠ 1)
    (hmem : (slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ∈ diffeoGroup o P) :
    ¬ Mod.IsPeriodic (QuotientGroup.mk (⟨slDiffeo o A, hmem⟩ : diffeoGroup o P) : Mod o P) := by
  rw [Mod.isPeriodic_mk_iff]
  rintro ⟨k, hk, hiso⟩
  have h1 := hiso.homotopic
  have h2 : (((slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ^ k :
      Circle × Circle ≃ₜ Circle × Circle) : C(Circle × Circle, Circle × Circle)) =
      monomialMap (A ^ k).1 := by
    rw [← coe_slDiffeo, map_pow]
    rfl
  have h3 : ((1 : Circle × Circle ≃ₜ Circle × Circle) : C(Circle × Circle, Circle × Circle)) =
      monomialMap 1 := by
    rw [monomialMap_one]
    rfl
  change (((slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ^ k :
      Circle × Circle ≃ₜ Circle × Circle) : C(Circle × Circle, Circle × Circle)).Homotopic
        ((1 : Circle × Circle ≃ₜ Circle × Circle) : C(Circle × Circle, Circle × Circle)) at h1
  rw [h2, h3] at h1
  exact hA k hk (Subtype.ext (monomialMap_homotopic_iff.1 h1))

/-- Whatever the marked points, the class of the linear diffeomorphism of a matrix of
`SL(2, ℤ)` whose trace has absolute value less than `2` is periodic: its twelfth power is the
identity. -/
theorem isPeriodic_mk_slDiffeo_of_abs_trace_lt_two {P : Set (Circle × Circle)}
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (htr : |A.1.trace| < 2)
    (hmem : (slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ∈ diffeoGroup o P) :
    Mod.IsPeriodic (QuotientGroup.mk (⟨slDiffeo o A, hmem⟩ : diffeoGroup o P) : Mod o P) := by
  rw [Mod.isPeriodic_mk_iff]
  refine ⟨12, by norm_num, ?_⟩
  have h : A ^ 12 = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow]
    exact pow_twelve_eq_one_of_abs_trace_lt_two _ A.det_coe htr
  have h2 : (slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ^ 12 = 1 := by
    rw [← SubgroupClass.coe_pow, ← map_pow, h, map_one]
    rfl
  change SmoothIsotopicThrough _ _ ((slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ^ 12) 1
  rw [h2]
  exact SmoothIsotopicThrough.refl (one_mem _) contMDiff_id

/-- The torus has infinitely many points. -/
theorem infinite_univ : (Set.univ : Set (Circle × Circle)).Infinite :=
  IsPreconnected.infinite_of_nontrivial isPreconnected_univ
    ⟨(1, 1), Set.mem_univ _, (-1, 1), Set.mem_univ _, fun h =>
      Circle.neg_ne_self 1 (congrArg Prod.fst h).symm⟩

/-- On the torus with every point marked, the class of the linear diffeomorphism of a matrix of
`SL(2, ℤ)` whose trace has absolute value greater than `2` is neither reducible nor periodic;
it is not pseudo-Anosov, the marked points being infinite in number. -/
theorem not_isReducible_and_not_isPeriodic_mk_slDiffeo_univ
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (htr : 2 < |A.1.trace|) :
    ¬ Mod.IsReducible (QuotientGroup.mk
        (⟨slDiffeo o A, slDiffeo_mem_diffeoGroup_univ o A⟩ : diffeoGroup o Set.univ) :
          Mod o (Set.univ : Set (Circle × Circle))) ∧
      ¬ Mod.IsPeriodic (QuotientGroup.mk
        (⟨slDiffeo o A, slDiffeo_mem_diffeoGroup_univ o A⟩ : diffeoGroup o Set.univ) :
          Mod o (Set.univ : Set (Circle × Circle))) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk
        (⟨slDiffeo o A, slDiffeo_mem_diffeoGroup_univ o A⟩ : diffeoGroup o Set.univ) :
          Mod o (Set.univ : Set (Circle × Circle))) := by
  refine ⟨Mod.not_isReducible_of_interior_subset (Set.subset_univ _) _, ?_,
    Mod.not_isPseudoAnosov_of_infinite infinite_univ _⟩
  refine not_isPeriodic_of_homotopic o (A := A.1) (fun f hf => ?_) A.det_coe htr
  have h := (Mod.mk_eq_mk_iff.1 hf).homotopic
  rwa [coe_slDiffeo] at h

/-- The mapping class of the linear diffeomorphism of the torus attached to an integer matrix
`A` of determinant `1` is pseudo-Anosov exactly when the trace of `A` has absolute value greater
than `2`. -/
theorem isPseudoAnosov_mk_monomialHomeo_iff (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1) :
    Mod.IsPseudoAnosov (QuotientGroup.mk
      (⟨monomialHomeo A, monomialHomeo_mem_diffeoGroup o A hdet⟩ :
        diffeoGroup o (∅ : Set (Circle × Circle))) : Mod o (∅ : Set (Circle × Circle))) ↔
      2 < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  constructor
  · intro hpA
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.1 hnot) with hlt | heq
    · refine hpA.not_isPeriodic ⟨_, rfl, 12, by norm_num, ?_⟩
      change SmoothIsotopicThrough _ _ (monomialHomeo A ^ 12) 1
      rw [monomialHomeo_pow_twelve A hdet hlt]
      exact SmoothIsotopicThrough.refl (one_mem _) contMDiff_id
    · obtain ⟨c, h1, h2, h3, h4⟩ := exists_invariant_curve_of_abs_trace_eq_two A hdet heq
      refine hpA.not_isReducible ⟨_, rfl, Subtype.val '' c, ⟨1, fun _ => c, fun _ => ⟨h1, h2, h3⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij, (Set.iUnion_const _).symm, ?_⟩, h4⟩
      obtain ⟨γ, -, hγ⟩ := h1
      exact ⟨_, Set.mem_image_of_mem _ (hγ ▸ Set.mem_range_self (1 : Circle))⟩
  · intro htr
    refine isPseudoAnosov_of_homotopic o (fun f hf => ?_) hdet htr
    exact (Mod.mk_eq_mk_iff.1 hf).homotopic

/-- The mapping class of the torus attached to a matrix `A` of `SL(2, ℤ)` is pseudo-Anosov
exactly when the trace of `A` has absolute value greater than `2`. -/
theorem isPseudoAnosov_modHom_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Mod.IsPseudoAnosov (modHom o A) ↔ 2 < |A.1.trace| :=
  isPseudoAnosov_mk_monomialHomeo_iff o (Matrix.SpecialLinearGroup.toGL A) A.det_coe

/-- The mapping class of the torus attached to a matrix of `SL(2, ℤ)` whose trace has absolute
value less than `2` is periodic: its twelfth power is trivial. -/
theorem isPeriodic_modHom_of_abs_trace_lt_two (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (htr : |A.1.trace| < 2) : Mod.IsPeriodic (modHom o A) := by
  apply Mod.isPeriodic_of_isOfFinOrder
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨12, by norm_num, ?_⟩
  rw [← map_pow]
  have h : A ^ 12 = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow]
    exact pow_twelve_eq_one_of_abs_trace_lt_two _ A.det_coe htr
  rw [h, map_one]

/-- The mapping class of the torus attached to a matrix of `SL(2, ℤ)` whose trace has absolute
value `2` is reducible: the linear diffeomorphism maps an essential curve onto itself. -/
theorem isReducible_modHom_of_abs_trace_eq_two (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (htr : |A.1.trace| = 2) : Mod.IsReducible (modHom o A) := by
  obtain ⟨c, h1, h2, h3, h4⟩ :=
    exists_invariant_curve_of_abs_trace_eq_two (Matrix.SpecialLinearGroup.toGL A) A.det_coe htr
  refine ⟨slDiffeo o A, rfl, Subtype.val '' c, ⟨1, fun _ => c, fun _ => ⟨h1, h2, h3⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, (Set.iUnion_const _).symm, ?_⟩, h4⟩
  obtain ⟨γ, -, hγ⟩ := h1
  exact ⟨_, Set.mem_image_of_mem _ (hγ ▸ Set.mem_range_self (1 : Circle))⟩

/-- The mapping class of Arnold's cat map `(z, w) ↦ (z ^ 2 * w, z * w)` is pseudo-Anosov. -/
theorem isPseudoAnosov_modHom_catMatrix : Mod.IsPseudoAnosov (modHom o catMatrix) := by
  rw [isPseudoAnosov_modHom_iff, trace_catMatrix]
  norm_num

/-- The mapping class of the Dehn twist `(z, w) ↦ (z * w, w)` of the torus is reducible. -/
theorem isReducible_modHom_twistMatrix : Mod.IsReducible (modHom o twistMatrix) :=
  isReducible_modHom_of_abs_trace_eq_two o twistMatrix (by rw [trace_twistMatrix]; norm_num)

/-- The mapping class of the Dehn twist of the torus is not periodic: it has infinite order. -/
theorem not_isPeriodic_modHom_twistMatrix : ¬ Mod.IsPeriodic (modHom o twistMatrix) := by
  rw [Mod.isPeriodic_iff_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h⟩
  rw [← map_pow, ← map_one (modHom o)] at h
  exact twistMatrix_pow_ne_one hk.ne' (modHom_injective o h)

end Torus
