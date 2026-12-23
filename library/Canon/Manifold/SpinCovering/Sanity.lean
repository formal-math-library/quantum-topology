import Canon.Manifold.SpinCovering
import Canon.Manifold.PuncturedTangentBundle
import Canon.Manifold.Orientation.Interval
import Canon.Surface.Torus
import Canon.Topology.Covering.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for spin structures as double coverings of spaces of tangent vectors

The deck automorphism: it commutes with the projection, has no fixed point, is an involution,
and is the only self-map with these properties; every fibre is a point together with its image;
on the trivial double covering `B × Bool → B` it exchanges the two copies; on a connected
two-sheeted covering it is the only deck transformation besides the identity. The two-sheeted
coverings are the double covers `IsDoubleCover` of `Canon.Topology.Covering.Basic`, on which the
deck automorphism is the only self-map over the base without fixed points.

Spin structures in general: they exist only in dimensions `1` and `2`; on a surface they are the
two-sheeted coverings of the punctured tangent bundle `Manifold.PuncturedTangentBundle` that are
connected over each point, on a 1-manifold with a given orientation they are the two-sheeted
coverings of the space of its positive tangent vectors, and the orientation is determined by the
spin structure; a spin structure covers no zero vector, covers the positive multiples of the
vectors it covers, and on a 1-manifold covers exactly one of `v` and `-v` for each nonzero `v`;
the identity map, and any map to the whole tangent bundle, is not a spin structure; a spin
structure is onto, and stays one after a homeomorphism of the total spaces, which conjugates the
deck automorphism.

Surfaces: the map `(x, w) ↦ (x, w²)` is a spin structure on the complex plane, with deck
automorphism `(x, w) ↦ (x, -w)`; the trivial double covering of the space of nonzero tangent
vectors is not a spin structure; a spin structure on a surface has no continuous section over a
punctured tangent plane.

Oriented 1-manifolds: the trivial double covering of the space of positive tangent vectors is a
spin structure, in particular on the real line, on a segment and on the unit circle; on the real
line oriented by the number `1` a spin structure covers exactly the pairs `(x, v)` with `v > 0`,
and on the unit circle with its counterclockwise orientation it covers the velocity of the
counterclockwise rotation and not that of the clockwise rotation.

The grading by an involution: membership in its two pieces, the action of the involution on
them, their complementarity when `2` is invertible, the cases of the identity, of the opposite
involution and of the exchange of coordinates, and its failure for multiplication by `2`.
-/

namespace Manifold.SpinCoveringTests

open scoped Manifold
open Module Set

/-! ### Two-sheeted coverings and their deck automorphism -/

section DoubleCovering

variable {P B : Type} [TopologicalSpace P] [TopologicalSpace B] {p : P → B}

/-- The trivial double covering: the projection `B × Bool → B` is a two-sheeted covering map. -/
theorem isDoubleCovering_fst : IsDoubleCovering (Prod.fst : B × Bool → B) :=
  ⟨isCoveringMap_fst_of_discreteTopology Bool, Set.ncard_preimage_fst_bool⟩

/-- A map is a two-sheeted covering exactly when it is a covering map each of whose fibres is a
pair of distinct points. -/
theorem isDoubleCovering_iff :
    IsDoubleCovering p ↔ IsCoveringMap p ∧ ∀ b, ∃ y y', y ≠ y' ∧ p ⁻¹' {b} = {y, y'} :=
  and_congr Iff.rfl (forall_congr' fun _ => Set.ncard_eq_two)

/-- The two-sheeted coverings are the double covers, in the sense of the structure
`IsDoubleCover`: the two say the same of a map. -/
theorem isDoubleCovering_iff_isDoubleCover : IsDoubleCovering p ↔ IsDoubleCover p :=
  ⟨fun h => ⟨h.1, fun b => (Nat.card_coe_set_eq _).trans (h.2 b)⟩,
    fun h => ⟨h.isCoveringMap, fun b => (Nat.card_coe_set_eq _).symm.trans (h.card_fiber b)⟩⟩

/-- The identity map of a nonempty space is not a two-sheeted covering: it has one sheet. -/
theorem not_isDoubleCovering_id [Nonempty B] : ¬ IsDoubleCovering (id : B → B) := by
  rintro ⟨-, h⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  have h1 := h b
  rw [Set.preimage_id, Set.ncard_singleton] at h1
  exact absurd h1 (by norm_num)

/-- A two-sheeted covering map is surjective. -/
theorem surjective (h : IsDoubleCovering p) : Function.Surjective p := by
  intro b
  have h1 : (p ⁻¹' {b}).Nonempty := by
    rw [← Set.ncard_pos (Set.finite_of_ncard_ne_zero (by rw [h.2 b]; norm_num)), h.2 b]
    norm_num
  exact h1

/-- A two-sheeted covering map stays one after a homeomorphism of the total spaces. -/
theorem comp_homeomorph {P' : Type} [TopologicalSpace P'] (h : IsDoubleCovering p)
    (e : P' ≃ₜ P) : IsDoubleCovering (p ∘ e) := by
  refine ⟨h.1.comp_homeomorph e, fun b => ?_⟩
  have h1 : (p ∘ e) ⁻¹' {b} = e.symm '' (p ⁻¹' {b}) := by
    ext y
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, mem_image]
    exact ⟨fun hy => ⟨e y, hy, e.symm_apply_apply y⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
  rw [h1, Set.ncard_image_of_injective _ e.symm.injective, h.2 b]

/-- A two-sheeted covering map stays one after a homeomorphism of the base spaces. -/
theorem homeomorph_comp {B' : Type} [TopologicalSpace B'] (h : IsDoubleCovering p)
    (e : B ≃ₜ B') : IsDoubleCovering (e ∘ p) := by
  refine ⟨h.1.homeomorph_comp e, fun b => ?_⟩
  have h1 : (e ∘ p) ⁻¹' {b} = p ⁻¹' {e.symm b} := by
    ext y
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff]
    exact ⟨fun hy => by rw [← hy, e.symm_apply_apply], fun hy => by rw [hy, e.apply_symm_apply]⟩
  rw [h1, h.2]

/-- The part of a two-sheeted covering over a subset of the base is a two-sheeted covering. -/
theorem restrictPreimage (h : IsDoubleCovering p) (t : Set B) :
    IsDoubleCovering (t.restrictPreimage p) := by
  refine ⟨h.1.restrictPreimage t, fun b => ?_⟩
  have h1 : Subtype.val '' (t.restrictPreimage p ⁻¹' {b}) = p ⁻¹' {(b : B)} := by
    ext y
    simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨hy, hyb⟩ => congrArg Subtype.val hyb, fun hy => ⟨?_, Subtype.ext hy⟩⟩
    rw [hy]
    exact b.2
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, h1, h.2]

/-- The product of an identity map with a two-sheeted covering map is one. -/
theorem prodMap_id {A : Type} [TopologicalSpace A] (h : IsDoubleCovering p) :
    IsDoubleCovering (Prod.map (id : A → A) p) := by
  refine ⟨h.1.prodMap_id, fun ⟨a, b⟩ => ?_⟩
  have h1 : Prod.map (id : A → A) p ⁻¹' {(a, b)} = (fun y => (a, y)) '' (p ⁻¹' {b}) := by
    ext ⟨a', y⟩
    simp only [mem_preimage, Prod.map_apply, id_eq, mem_singleton_iff, Prod.mk.injEq, mem_image]
    exact ⟨fun ⟨h1, h2⟩ => ⟨y, h2, h1.symm, rfl⟩, by rintro ⟨z, hz, h1, rfl⟩; exact ⟨h1.symm, hz⟩⟩
  rw [h1, Set.ncard_image_of_injective _ (Prod.mk_right_injective a), h.2]

/-- The deck automorphism commutes with the projection. -/
theorem apply_sheetSwap (h : IsDoubleCovering p) (y : P) : p (h.sheetSwap y) = p y :=
  h.apply_otherPoint y

/-- The deck automorphism has no fixed point. -/
theorem sheetSwap_ne (h : IsDoubleCovering p) (y : P) : h.sheetSwap y ≠ y :=
  h.otherPoint_ne y

/-- The deck automorphism is an involution. -/
theorem sheetSwap_sheetSwap (h : IsDoubleCovering p) (y : P) :
    h.sheetSwap (h.sheetSwap y) = y :=
  h.otherPoint_otherPoint y

/-- The deck automorphism is its own inverse. -/
theorem sheetSwap_symm (h : IsDoubleCovering p) : h.sheetSwap.symm = h.sheetSwap :=
  rfl

/-- The deck automorphism is determined by its two properties: the image of `y` is the only
point of the fibre of `y` other than `y`. -/
theorem eq_sheetSwap_iff (h : IsDoubleCovering p) (y y' : P) :
    y' = h.sheetSwap y ↔ y' ≠ y ∧ p y' = p y :=
  ⟨by rintro rfl; exact ⟨sheetSwap_ne h y, apply_sheetSwap h y⟩, fun hy =>
    Set.eq_of_ne_of_ncard_preimage_eq_two h.2 hy.1 hy.2 (sheetSwap_ne h y) (apply_sheetSwap h y)⟩

/-- Every fibre of a two-sheeted covering is a point together with its image under the deck
automorphism. -/
theorem preimage_eq_pair (h : IsDoubleCovering p) (y : P) :
    p ⁻¹' {p y} = {y, h.sheetSwap y} := by
  ext z
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  refine ⟨fun hz => ?_, ?_⟩
  · by_cases hzy : z = y
    · exact Or.inl hzy
    · exact Or.inr ((eq_sheetSwap_iff h y z).2 ⟨hzy, hz⟩)
  · rintro (rfl | rfl)
    · rfl
    · exact apply_sheetSwap h y

/-- A self-map of the total space that moves every point inside its fibre is the deck
automorphism. -/
theorem eq_sheetSwap_of_ne (h : IsDoubleCovering p) (g : P → P) (hg : ∀ y, p (g y) = p y)
    (hne : ∀ y, g y ≠ y) : g = h.sheetSwap :=
  funext fun y => (eq_sheetSwap_iff h y (g y)).2 ⟨hne y, hg y⟩

/-- On a double cover in the sense of `IsDoubleCover`, a self-map of the total space that moves
every point inside its fibre is the deck automorphism. -/
theorem eq_sheetSwap_of_isDoubleCover (h : IsDoubleCover p) (g : P → P)
    (hg : ∀ y, p (g y) = p y) (hne : ∀ y, g y ≠ y) :
    g = (isDoubleCovering_iff_isDoubleCover.2 h).sheetSwap :=
  eq_sheetSwap_of_ne _ g hg hne

/-- The deck automorphism of the trivial double covering exchanges the two copies of the
base. -/
theorem sheetSwap_fst (h : IsDoubleCovering (Prod.fst : B × Bool → B)) (b : B) (i : Bool) :
    h.sheetSwap (b, i) = (b, !i) :=
  ((eq_sheetSwap_iff h (b, i) (b, !i)).2 ⟨by simp, rfl⟩).symm

/-- The deck automorphism of the trivial double covering is not the identity. -/
theorem sheetSwap_fst_ne_refl [Nonempty B] (h : IsDoubleCovering (Prod.fst : B × Bool → B)) :
    h.sheetSwap ≠ Homeomorph.refl _ := by
  obtain ⟨b⟩ := ‹Nonempty B›
  intro h1
  have h2 := sheetSwap_fst h b true
  rw [h1] at h2
  simp at h2

/-- On a connected two-sheeted covering, the identity and the deck automorphism are the only
continuous self-maps of the total space over the base: the deck group has two elements. -/
theorem eq_id_or_eq_sheetSwap [PreconnectedSpace P] (h : IsDoubleCovering p) (g : P → P)
    (hg : Continuous g) (hpg : ∀ y, p (g y) = p y) : g = id ∨ g = h.sheetSwap := by
  by_cases hfix : ∃ y, g y = y
  · obtain ⟨y, hy⟩ := hfix
    exact Or.inl (h.1.eq_of_comp_eq hg continuous_id (funext hpg) y hy)
  · exact Or.inr (eq_sheetSwap_of_ne h g hpg fun y hy => hfix ⟨y, hy⟩)

/-- A connected two-sheeted covering is not trivial: it has no continuous section. -/
theorem not_exists_section [ConnectedSpace P] (h : IsDoubleCovering p) :
    ¬ ∃ s : B → P, Continuous s ∧ ∀ b, p (s b) = b := by
  rintro ⟨s, hs, hps⟩
  have hopen : IsOpen (range s) := by
    have h1 : IsLocalHomeomorph s := by
      refine IsLocalHomeomorph.of_comp ?_ h.1.isLocalHomeomorph hs
      have : p ∘ s = id := funext hps
      rw [this]
      exact (Homeomorph.refl B).isLocalHomeomorph
    exact h1.isOpenMap.isOpen_range
  have hcompl : (range s)ᶜ = h.sheetSwap '' range s := by
    ext y
    simp only [mem_compl_iff, mem_range, mem_image, exists_exists_eq_and]
    constructor
    · intro hy
      refine ⟨p y, ?_⟩
      have h1 : s (p y) = h.sheetSwap y :=
        (eq_sheetSwap_iff h y _).2 ⟨fun h2 => hy ⟨p y, h2⟩, hps (p y)⟩
      rw [h1, sheetSwap_sheetSwap]
    · rintro ⟨b, rfl⟩ ⟨b', hb'⟩
      have h1 : b' = b := by
        have := congrArg p hb'
        rwa [hps, apply_sheetSwap h, hps] at this
      rw [h1] at hb'
      exact sheetSwap_ne h (s b) hb'.symm
  have hclopen : IsClopen (range s) :=
    ⟨⟨by rw [hcompl]; exact h.sheetSwap.isOpenMap _ hopen⟩, hopen⟩
  obtain ⟨y⟩ := (inferInstance : Nonempty P)
  have huniv : range s = univ := hclopen.eq_univ ⟨s (p y), mem_range_self _⟩
  have h1 : h.sheetSwap (s (p y)) ∈ (range s)ᶜ := by
    rw [hcompl]
    exact mem_image_of_mem _ (mem_range_self _)
  rw [huniv] at h1
  exact h1 (mem_univ _)

end DoubleCovering

/-! ### Tangent vectors pointing in the positive direction -/

section Positive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Orientation I M}

/-- On a 1-manifold a tangent vector pointing in the positive direction is not zero. -/
theorem ne_zero_of_isPositive (hE : finrank ℝ E = 1) {v : TangentBundle I M}
    (h : o.IsPositive v) : v.2 ≠ 0 := by
  obtain ⟨b, -, hb⟩ := h
  rw [← hb ⟨0, by rw [hE]; norm_num⟩]
  exact b.ne_zero _

/-- No tangent vector points in the positive direction both for an orientation and for the
reversed orientation. -/
theorem not_isPositive_neg {v : TangentBundle I M} (h : o.IsPositive v) :
    ¬ (-o).IsPositive v := by
  obtain ⟨b, hb, hbv⟩ := h
  rintro ⟨b', hb', hbv'⟩
  have h1 : b' = b := Basis.eq_of_apply_eq fun i => (hbv' i).trans (hbv i).symm
  rw [h1, hb] at hb'
  exact Module.Ray.ne_neg_self _ hb'

omit [IsManifold I 1 M] in
/-- On a 1-manifold, the basis of a tangent line formed by the opposite of the vector of a given
basis has the opposite orientation. -/
theorem exists_basis_neg (hE : finrank ℝ E = 1) {x : M}
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    ∃ b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b'.orientation = -b.orientation ∧ ∀ i, b' i = -b i := by
  have i₀ : Fin (finrank ℝ E) := ⟨0, by rw [hE]; norm_num⟩
  have hsub : ∀ i : Fin (finrank ℝ E), i = i₀ := fun i =>
    Fin.ext (by have := i.2; have := i₀.2; omega)
  refine ⟨b.unitsSMul (Function.update 1 i₀ (-1)), b.orientation_neg_single i₀, fun i => ?_⟩
  rw [Basis.unitsSMul_apply, hsub i, Function.update_self, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_smul]

/-- On a 1-manifold, a tangent vector points in the positive direction for the reversed
orientation exactly when its opposite points in the positive direction. -/
theorem isPositive_neg_iff (hE : finrank ℝ E = 1) {x : M} {v : TangentSpace I x} :
    (-o).IsPositive ⟨x, v⟩ ↔ o.IsPositive ⟨x, -v⟩ := by
  constructor
  · rintro ⟨b, hb, hbv⟩
    obtain ⟨b', hb', hbv'⟩ := exists_basis_neg hE b
    refine ⟨b', ?_, fun i => by rw [hbv' i, hbv i]⟩
    rw [hb', hb]
    exact neg_neg (o.toFun x)
  · rintro ⟨b, hb, hbv⟩
    obtain ⟨b', hb', hbv'⟩ := exists_basis_neg hE b
    refine ⟨b', ?_, fun i => by rw [hbv' i, hbv i]; exact neg_neg v⟩
    rw [hb', hb]
    rfl

/-- On a 1-manifold, every nonzero tangent vector points in the positive direction for the
orientation or for the reversed orientation. -/
theorem isPositive_or_isPositive_neg (hE : finrank ℝ E = 1) (v : TangentBundle I M)
    (hv : v.2 ≠ 0) : o.IsPositive v ∨ (-o).IsPositive v := by
  have : Unique (Fin (finrank ℝ E)) := hE ▸ (inferInstance : Unique (Fin 1))
  have hfin : finrank ℝ (TangentSpace I v.proj) = 1 := hE
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I v.proj) :=
    FiniteDimensional.basisSingleton (Fin (finrank ℝ E)) hfin v.2 hv
  have hb : ∀ i, b i = v.2 := fun i => FiniteDimensional.basisSingleton_apply _ hfin v.2 hv i
  rcases b.orientation_eq_or_eq_neg (o.toFun v.proj) with h | h
  · exact Or.inl ⟨b, h.symm, hb⟩
  · refine Or.inr ⟨b, ?_, hb⟩
    change b.orientation = -(o.toFun v.proj)
    rw [h]
    exact (neg_neg b.orientation).symm

/-- A positive multiple of a tangent vector pointing in the positive direction points in the
positive direction. -/
theorem isPositive_smul {x : M} {v : TangentSpace I x} {c : ℝ} (hc : 0 < c)
    (h : o.IsPositive ⟨x, v⟩) : o.IsPositive ⟨x, c • v⟩ := by
  obtain ⟨b, hb, hbv⟩ := h
  refine ⟨b.unitsSMul fun _ => Units.mk0 c hc.ne', ?_, fun i => ?_⟩
  · rw [Basis.orientation_unitsSMul, hb]
    refine Module.Ray.units_smul_of_pos _ ?_ _
    rw [Units.val_inv_eq_inv_val, inv_pos, Units.coe_prod]
    exact Finset.prod_pos fun _ _ => hc
  · rw [Basis.unitsSMul_apply, hbv i]
    rfl

/-- There is a basis of the real line formed by the number `1`. -/
theorem exists_basis_real : ∃ b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ, ∀ i, b i = 1 :=
  ⟨(Basis.singleton (Fin 1) ℝ).reindex (finCongr (Module.finrank_self ℝ).symm), fun i => by
    simp⟩

/-- On the real line, oriented by the basis formed by the number `1`, the tangent vectors
pointing in the positive direction are the pairs `(x, v)` with `v > 0`. -/
theorem isPositive_real_iff (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) (hb : ∀ i, b i = 1) (x v : ℝ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation).IsPositive
      (⟨x, v⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) ↔ 0 < v := by
  have hE : finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hpos : ∀ w : ℝ, 0 < w → (Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation).IsPositive
      (⟨x, w⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := fun w hw => by
    have h1 : (Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation).IsPositive
        (⟨x, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := ⟨b, rfl, hb⟩
    exact (congrArg (fun u : ℝ => (Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation).IsPositive
      (⟨x, u⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (mul_one w)).mp (isPositive_smul hw h1)
  refine ⟨fun h => ?_, hpos v⟩
  by_contra hv
  have hv0 : v ≠ 0 := ne_zero_of_isPositive hE h
  have h3 := hpos (-v) (by rcases lt_or_gt_of_ne hv0 with h4 | h4 <;> linarith)
  exact not_isPositive_neg h ((isPositive_neg_iff hE).2 h3)

/-- An orientation of a 1-manifold is determined by its positive tangent vectors. -/
theorem orientation_eq_of_isPositive_eq (hE : finrank ℝ E = 1) {o o' : Orientation I M}
    (h : {v | o.IsPositive v} = {v | o'.IsPositive v}) : o = o' := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; norm_num)
  have key : ∀ x, o.toFun x = o'.toFun x := fun x => by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have h1 : ∃ w : TangentSpace I x, o.IsPositive ⟨x, w⟩ := by
      rcases isPositive_or_isPositive_neg (o := o) hE (⟨x, e⟩ : TangentBundle I M) he with h2 | h2
      · exact ⟨e, h2⟩
      · exact ⟨-e, (isPositive_neg_iff hE).1 h2⟩
    obtain ⟨w, hw⟩ := h1
    have hw' : o'.IsPositive ⟨x, w⟩ := by
      have h2 : (⟨x, w⟩ : TangentBundle I M) ∈ {v | o.IsPositive v} := hw
      rw [h] at h2
      exact h2
    obtain ⟨b, hb, hbv⟩ := hw
    obtain ⟨b', hb', hbv'⟩ := hw'
    have h3 : b' = b := Basis.eq_of_apply_eq fun i => (hbv' i).trans (hbv i).symm
    rw [← hb, ← hb', h3]
  obtain ⟨f, hf⟩ := o
  obtain ⟨f', hf'⟩ := o'
  have h4 : f = f' := funext key
  subst h4
  rfl

/-- On a nonempty 1-manifold some tangent vector points in the positive direction. -/
theorem exists_isPositive [Nonempty M] (hE : finrank ℝ E = 1) (o : Orientation I M) :
    ∃ v : TangentBundle I M, o.IsPositive v := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; norm_num)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  rcases isPositive_or_isPositive_neg (o := o) hE (⟨x, e⟩ : TangentBundle I M) he with h2 | h2
  · exact ⟨_, h2⟩
  · exact ⟨_, (isPositive_neg_iff hE).1 h2⟩

end Positive

/-! ### Spin structures -/

section SpinStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {P : Type} [TopologicalSpace P] {B : Set (TangentBundle I M)} {p : P → B}

/-- A spin structure exists only on a manifold of dimension `1` or `2`. -/
theorem finrank_eq_of_isSpinStructure (h : IsSpinStructure B p) :
    finrank ℝ E = 1 ∨ finrank ℝ E = 2 := by
  rcases h.surface_or_curve with h1 | h1
  · exact Or.inr h1.1
  · exact Or.inl h1.1

/-- The base of a spin structure on a surface is the space of its nonzero tangent vectors. -/
theorem eq_setOf_ne_zero_of_isSpinStructure (hE : finrank ℝ E = 2) (h : IsSpinStructure B p) :
    B = {v | v.2 ≠ 0} := by
  rcases h.surface_or_curve with h1 | h1
  · exact h1.2.1
  · exact absurd (h1.1.symm.trans hE) (by norm_num)

/-- The base of a spin structure on a 1-manifold is the space of the positive tangent vectors
of exactly one orientation: the orientation is determined by the spin structure. -/
theorem existsUnique_orientation_of_isSpinStructure (hE : finrank ℝ E = 1)
    (h : IsSpinStructure B p) : ∃! o : Orientation I M, B = {v | o.IsPositive v} := by
  rcases h.surface_or_curve with h1 | ⟨-, o, ho⟩
  · exact absurd (h1.1.symm.trans hE) (by norm_num)
  · exact ⟨o, ho, fun o' ho' => orientation_eq_of_isPositive_eq hE (ho'.symm.trans ho)⟩

/-- On a surface, the spin structures are the two-sheeted coverings of the punctured tangent
bundle, that is, the covering maps onto it each of whose fibres is a pair of distinct points,
whose part over each point of the surface is connected. -/
theorem isSpinStructure_puncturedTangentBundle_iff (hE : finrank ℝ E = 2)
    (p : P → PuncturedTangentBundle I M) :
    IsSpinStructure {v | v.2 ≠ 0} p ↔
      (IsCoveringMap p ∧ ∀ v, ∃ y y', y ≠ y' ∧ p ⁻¹' {v} = {y, y'}) ∧
        ∀ x : M, IsConnected ((PuncturedTangentBundle.proj ∘ p) ⁻¹' {x}) := by
  rw [← isDoubleCovering_iff]
  constructor
  · intro h
    refine ⟨h.isDoubleCovering, ?_⟩
    rcases h.surface_or_curve with h1 | h1
    · exact h1.2.2
    · exact absurd (h1.1.symm.trans hE) (by norm_num)
  · exact fun h => ⟨h.1, Or.inl ⟨hE, rfl, h.2⟩⟩

/-- On a 1-manifold with an orientation `o`, the spin structures are the two-sheeted coverings
of the space of positive tangent vectors, that is, the covering maps onto it each of whose
fibres is a pair of distinct points. -/
theorem isSpinStructure_positive_iff (hE : finrank ℝ E = 1) (o : Orientation I M)
    (p : P → ({v | o.IsPositive v} : Set (TangentBundle I M))) :
    IsSpinStructure {v | o.IsPositive v} p ↔
      IsCoveringMap p ∧ ∀ v, ∃ y y', y ≠ y' ∧ p ⁻¹' {v} = {y, y'} := by
  rw [← isDoubleCovering_iff]
  exact ⟨fun h => h.isDoubleCovering, fun h => ⟨h, Or.inr ⟨hE, o, rfl⟩⟩⟩

/-- A spin structure covers no zero vector. -/
theorem ne_zero_of_mem_of_isSpinStructure (h : IsSpinStructure B p) {v : TangentBundle I M}
    (hv : v ∈ B) : v.2 ≠ 0 := by
  rcases h.surface_or_curve with ⟨-, hB, -⟩ | ⟨hE, o, hB⟩
  · rw [hB] at hv
    exact hv
  · rw [hB] at hv
    exact ne_zero_of_isPositive hE hv

/-- A spin structure covers the positive multiples of the tangent vectors that it covers. -/
theorem smul_mem_of_isSpinStructure (h : IsSpinStructure B p) {x : M} {v : TangentSpace I x}
    {c : ℝ} (hc : 0 < c) (hv : (⟨x, v⟩ : TangentBundle I M) ∈ B) :
    (⟨x, c • v⟩ : TangentBundle I M) ∈ B := by
  rcases h.surface_or_curve with ⟨-, hB, -⟩ | ⟨-, o, hB⟩
  · rw [hB] at hv ⊢
    exact smul_ne_zero hc.ne' hv
  · rw [hB] at hv ⊢
    exact isPositive_smul hc hv

/-- On a 1-manifold a spin structure does not cover the opposite of a tangent vector that it
covers: it covers the vectors of one direction only. -/
theorem neg_notMem_of_isSpinStructure (hE : finrank ℝ E = 1) (h : IsSpinStructure B p) {x : M}
    {v : TangentSpace I x} (hv : (⟨x, v⟩ : TangentBundle I M) ∈ B) :
    (⟨x, -v⟩ : TangentBundle I M) ∉ B := by
  obtain ⟨o, ho, -⟩ := existsUnique_orientation_of_isSpinStructure hE h
  rw [ho] at hv ⊢
  exact fun h1 => not_isPositive_neg hv ((isPositive_neg_iff hE).2 h1)

/-- On a 1-manifold a spin structure covers every nonzero tangent vector or its opposite. -/
theorem mem_or_neg_mem_of_isSpinStructure (hE : finrank ℝ E = 1) (h : IsSpinStructure B p)
    {x : M} {v : TangentSpace I x} (hv : v ≠ 0) :
    (⟨x, v⟩ : TangentBundle I M) ∈ B ∨ (⟨x, -v⟩ : TangentBundle I M) ∈ B := by
  obtain ⟨o, ho, -⟩ := existsUnique_orientation_of_isSpinStructure hE h
  rw [ho]
  rcases isPositive_or_isPositive_neg (o := o) hE (⟨x, v⟩ : TangentBundle I M) hv with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ((isPositive_neg_iff hE).1 h1)

/-- On a 1-manifold the space of nonzero tangent vectors is not the base of a spin structure,
as soon as the manifold has a point: only the vectors of the positive direction are covered. -/
theorem not_isSpinStructure_setOf_ne_zero_of_finrank_eq_one [Nonempty M] (hE : finrank ℝ E = 1)
    (p : P → PuncturedTangentBundle I M) : ¬ IsSpinStructure {v | v.2 ≠ 0} p := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; norm_num)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  exact neg_notMem_of_isSpinStructure hE h (x := x) (v := e) he (neg_ne_zero.2 he)

/-- The base of a spin structure on a nonempty manifold is not empty. -/
theorem nonempty_of_isSpinStructure [Nonempty M] (h : IsSpinStructure B p) : B.Nonempty := by
  rcases h.surface_or_curve with ⟨hE, hB, -⟩ | ⟨hE, o, hB⟩
  · obtain ⟨x⟩ := ‹Nonempty M›
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; norm_num)
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    rw [hB]
    exact ⟨(⟨x, e⟩ : TangentBundle I M), he⟩
  · rw [hB]
    exact exists_isPositive hE o

/-- The whole tangent bundle of a nonempty manifold is not the base of a spin structure: the
zero vectors are not covered. -/
theorem not_isSpinStructure_univ [Nonempty M] (p : P → (univ : Set (TangentBundle I M))) :
    ¬ IsSpinStructure univ p := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  exact ne_zero_of_mem_of_isSpinStructure h (mem_univ (⟨x, 0⟩ : TangentBundle I M)) rfl

/-- The identity map of a space of tangent vectors of a nonempty manifold is not a spin
structure: it has one sheet. -/
theorem not_isSpinStructure_id [Nonempty M] : ¬ IsSpinStructure B (id : B → B) := by
  intro h
  have : Nonempty B := (nonempty_of_isSpinStructure h).to_subtype
  exact not_isDoubleCovering_id h.isDoubleCovering

/-- A spin structure is onto its base. -/
theorem surjective_of_isSpinStructure (h : IsSpinStructure B p) : Function.Surjective p :=
  surjective h.isDoubleCovering

/-- A spin structure is a double cover of its base, in the sense of the structure
`IsDoubleCover`. -/
theorem isDoubleCover_of_isSpinStructure (h : IsSpinStructure B p) : IsDoubleCover p :=
  isDoubleCovering_iff_isDoubleCover.1 h.isDoubleCovering

/-- Every fibre of a spin structure is a point together with its image under the deck
automorphism, and these two points are different. -/
theorem preimage_eq_pair_of_isSpinStructure (h : IsSpinStructure B p) (y : P) :
    p ⁻¹' {p y} = {y, h.isDoubleCovering.sheetSwap y} ∧ h.isDoubleCovering.sheetSwap y ≠ y :=
  ⟨preimage_eq_pair h.isDoubleCovering y, sheetSwap_ne h.isDoubleCovering y⟩

/-- The deck automorphism of a spin structure preserves the part over each point of the
manifold. -/
theorem proj_sheetSwap_of_isSpinStructure (h : IsSpinStructure B p) (y : P) :
    (p (h.isDoubleCovering.sheetSwap y)).1.proj = (p y).1.proj := by
  rw [apply_sheetSwap h.isDoubleCovering]

/-- A spin structure stays one after a homeomorphism of the total spaces. -/
theorem isSpinStructure_comp_homeomorph {P' : Type} [TopologicalSpace P']
    (h : IsSpinStructure B p) (e : P' ≃ₜ P) : IsSpinStructure B (p ∘ e) := by
  refine ⟨comp_homeomorph h.isDoubleCovering e, ?_⟩
  rcases h.surface_or_curve with ⟨hE, hB, hc⟩ | h1
  · refine Or.inl ⟨hE, hB, fun x => ?_⟩
    have h1 : {y : P' | ((p ∘ e) y).1.proj = x} = e.symm '' {y : P | (p y).1.proj = x} := by
      ext y
      simp only [mem_ofPred_eq, Function.comp_apply, mem_image]
      exact ⟨fun hy => ⟨e y, hy, e.symm_apply_apply y⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    rw [h1]
    exact (hc x).image _ e.symm.continuous.continuousOn
  · exact Or.inr h1

/-- The deck automorphism of a spin structure composed with a homeomorphism `e` of the total
spaces is the conjugate by `e` of the deck automorphism. -/
theorem sheetSwap_comp_homeomorph {P' : Type} [TopologicalSpace P'] (h : IsSpinStructure B p)
    (e : P' ≃ₜ P) (y : P') :
    (isSpinStructure_comp_homeomorph h e).isDoubleCovering.sheetSwap y =
      e.symm (h.isDoubleCovering.sheetSwap (e y)) := by
  refine ((eq_sheetSwap_iff _ _ _).2 ⟨fun h1 => ?_, ?_⟩).symm
  · have h2 := congrArg e h1
    rw [e.apply_symm_apply] at h2
    exact sheetSwap_ne h.isDoubleCovering (e y) h2
  · simp only [Function.comp_apply, e.apply_symm_apply]
    exact apply_sheetSwap h.isDoubleCovering (e y)

/-- A spin structure on a surface is nontrivial over each punctured tangent plane: it has no
continuous section over the nonzero tangent vectors at a point. -/
theorem not_exists_section_of_isSpinStructure (hE : finrank ℝ E = 2) (h : IsSpinStructure B p)
    (x : M) : ¬ ∃ s : {v : B // v.1.proj = x} → P, Continuous s ∧ ∀ v, p (s v) = v := by
  rintro ⟨s, hs, hps⟩
  have hc : IsConnected {y : P | (p y).1.proj = x} := by
    rcases h.surface_or_curve with h1 | h1
    · exact h1.2.2 x
    · exact absurd (h1.1.symm.trans hE) (by norm_num)
  have : ConnectedSpace (p ⁻¹' {v : B | v.1.proj = x}) := isConnected_iff_connectedSpace.1 hc
  have hmem : ∀ v : {v : B // v.1.proj = x}, s v ∈ p ⁻¹' {v : B | v.1.proj = x} := fun v => by
    rw [mem_preimage, hps v]
    exact v.2
  exact not_exists_section (restrictPreimage h.isDoubleCovering {v : B | v.1.proj = x})
    ⟨fun v => ⟨s v, hmem v⟩, hs.subtype_mk _, fun v => Subtype.ext (hps v)⟩

/-- The trivial double covering of the space of nonzero tangent vectors of a nonempty surface
is not a spin structure: over a punctured tangent plane it is two copies of the plane, which is
not connected. -/
theorem not_isSpinStructure_fst_setOf_ne_zero [Nonempty M] (hE : finrank ℝ E = 2) :
    ¬ IsSpinStructure {v | v.2 ≠ 0}
      (Prod.fst : PuncturedTangentBundle I M × Bool → PuncturedTangentBundle I M) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; norm_num)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let v : PuncturedTangentBundle I M := ⟨⟨x, e⟩, he⟩
  have hc := ((isSpinStructure_puncturedTangentBundle_iff hE _).1 h).2 x
  have h1 := (hc.isPreconnected.image Prod.snd continuous_snd.continuousOn).subsingleton
  have h2 : true = false := h1 ⟨(v, true), rfl, rfl⟩ ⟨(v, false), rfl, rfl⟩
  exact absurd h2 (by simp)

/-- On an oriented 1-manifold the trivial double covering of the space of positive tangent
vectors is a spin structure. -/
theorem isSpinStructure_fst_setOf_isPositive (hE : finrank ℝ E = 1) (o : Orientation I M) :
    IsSpinStructure {v | o.IsPositive v}
      (Prod.fst : ({v | o.IsPositive v} : Set (TangentBundle I M)) × Bool →
        ({v | o.IsPositive v} : Set (TangentBundle I M))) :=
  ⟨isDoubleCovering_fst, Or.inr ⟨hE, o, rfl⟩⟩

end SpinStructure

/-! ### The spin structure of the complex plane -/

section Complex

/-- The squaring map of the punctured complex plane. -/
def sq (w : {w : ℂ // w ≠ 0}) : {w : ℂ // w ≠ 0} :=
  ⟨(w : ℂ) ^ 2, pow_ne_zero 2 w.2⟩

/-- The squaring map of the punctured complex plane is a two-sheeted covering map. -/
theorem isDoubleCovering_sq : IsDoubleCovering sq := by
  refine ⟨isCoveringMap_npow 2 (by norm_num), fun z => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = z := ⟨_, Complex.cpow_nat_inv_pow (z : ℂ) two_ne_zero⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact z.2 (by rw [← hw]; norm_num)
  have h1 : sq ⁻¹' {z} = {⟨w, hw0⟩, ⟨-w, neg_ne_zero.2 hw0⟩} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Subtype.ext_iff, sq]
    rw [← hw, sq_eq_sq_iff_eq_or_eq_neg]
  rw [h1]
  refine Set.ncard_pair ?_
  rw [Ne, Subtype.mk.injEq]
  exact fun h2 => hw0 (self_eq_neg.1 h2)

/-- The punctured complex plane is connected. -/
theorem connectedSpace_punctured : ConnectedSpace {w : ℂ // w ≠ 0} :=
  Subtype.connectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) (0 : ℂ))

/-- The space of nonzero tangent vectors of the complex plane is the product of the plane and
the punctured plane. -/
def puncturedEquiv : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ ≃ₜ ℂ × {w : ℂ // w ≠ 0} where
  toFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  invFun z := ⟨(⟨z.1, (z.2 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ), z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h1 : Continuous fun v : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ =>
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ) v.1 :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp continuous_subtype_val
    exact (continuous_fst.comp h1).prodMk ((continuous_snd.comp h1).subtype_mk _)
  continuous_invFun := by
    have h1 : Continuous fun z : ℂ × {w : ℂ // w ≠ 0} =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z.1, (z.2 : ℂ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact h1.subtype_mk _

/-- The map `(x, w) ↦ (x, w²)` from the product of the complex plane and the punctured plane to
the space of nonzero tangent vectors of the complex plane. -/
def sqCover (z : ℂ × {w : ℂ // w ≠ 0}) : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ :=
  ⟨⟨z.1, (z.2 : ℂ) ^ 2⟩, pow_ne_zero 2 z.2.2⟩

/-- The map `(x, w) ↦ (x, w²)` is a spin structure on the complex plane. -/
theorem isSpinStructure_sqCover : IsSpinStructure {v | v.2 ≠ 0} sqCover := by
  refine ⟨?_, Or.inl ⟨Complex.finrank_real_complex, rfl, fun x => ?_⟩⟩
  · have h1 : sqCover = puncturedEquiv.symm ∘ Prod.map id sq := rfl
    rw [h1]
    exact homeomorph_comp (prodMap_id isDoubleCovering_sq) puncturedEquiv.symm
  · have h1 : {y : ℂ × {w : ℂ // w ≠ 0} | (sqCover y).1.proj = x} = range fun w => (x, w) := by
      ext ⟨x', w⟩
      simp only [mem_ofPred_eq, mem_range, Prod.mk.injEq, exists_eq_right]
      exact eq_comm
    rw [h1]
    have := connectedSpace_punctured
    exact isConnected_range (by fun_prop)

/-- There is a spin structure on the complex plane. -/
theorem exists_isSpinStructure_complex :
    ∃ (P : Type) (_ : TopologicalSpace P) (p : P → PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ),
      IsSpinStructure {v | v.2 ≠ 0} p :=
  ⟨_, _, sqCover, isSpinStructure_sqCover⟩

/-- The deck automorphism of the spin structure `(x, w) ↦ (x, w²)` of the complex plane is
`(x, w) ↦ (x, -w)`. -/
theorem sheetSwap_sqCover (x : ℂ) (w : {w : ℂ // w ≠ 0}) :
    isSpinStructure_sqCover.isDoubleCovering.sheetSwap (x, w) = (x, ⟨-w, neg_ne_zero.2 w.2⟩) := by
  refine ((eq_sheetSwap_iff _ _ _).2 ⟨?_, ?_⟩).symm
  · rw [Ne, Prod.mk.injEq, Subtype.ext_iff]
    exact fun h2 => w.2 (self_eq_neg.1 h2.2.symm)
  · exact Subtype.ext
      (congrArg (fun u : ℂ => (⟨x, u⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) (neg_sq (w : ℂ)))

end Complex

/-! ### Spin structures on the real line, on a segment and on the circle -/

section Curve

/-- The trivial double covering of the space of positive tangent vectors of the real line,
oriented by a basis, is a spin structure. -/
theorem isSpinStructure_real (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) :
    IsSpinStructure {v | (Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation).IsPositive v}
      (Prod.fst : ({v | (Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation).IsPositive v} :
        Set (TangentBundle 𝓘(ℝ, ℝ) ℝ)) × Bool → _) :=
  isSpinStructure_fst_setOf_isPositive (Module.finrank_self ℝ) _

/-- On the real line oriented by the basis formed by the number `1`, a spin structure covers
exactly the tangent vectors `(x, v)` with `v > 0`. -/
theorem exists_apply_eq_iff_of_isSpinStructure_real (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ)
    (hb : ∀ i, b i = 1) {P : Type} [TopologicalSpace P]
    (p : P → ({v | (Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation).IsPositive v} :
      Set (TangentBundle 𝓘(ℝ, ℝ) ℝ)))
    (h : IsSpinStructure _ p) (x v : ℝ) :
    (∃ y, (p y : TangentBundle 𝓘(ℝ, ℝ) ℝ) = ⟨x, v⟩) ↔ 0 < v := by
  rw [← isPositive_real_iff b hb x v]
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy]
    exact (p y).2
  · intro hv
    obtain ⟨y, hy⟩ := surjective_of_isSpinStructure h ⟨_, hv⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- There is no spin structure, in the sense for surfaces, on the real line. -/
theorem not_isSpinStructure_setOf_ne_zero_real {P : Type} [TopologicalSpace P]
    (p : P → PuncturedTangentBundle 𝓘(ℝ, ℝ) ℝ) : ¬ IsSpinStructure {v | v.2 ≠ 0} p :=
  not_isSpinStructure_setOf_ne_zero_of_finrank_eq_one (Module.finrank_self ℝ) p

/-- The trivial double covering of the space of positive tangent vectors of a segment with its
standard orientation is a spin structure on the segment. -/
theorem isSpinStructure_icc (x y : ℝ) [Fact (x < y)] :
    IsSpinStructure {v | (Orientation.icc x y).IsPositive v}
      (Prod.fst : ({v | (Orientation.icc x y).IsPositive v} :
        Set (TangentBundle (𝓡∂ 1) (Icc x y))) × Bool → _) :=
  isSpinStructure_fst_setOf_isPositive (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) _

/-- On the unit circle with its counterclockwise orientation, the velocity of the
counterclockwise rotation points in the positive direction. -/
theorem isPositive_circleTangent (x : Circle) :
    Surface.circleOrientation.IsPositive
      (⟨x, Surface.circleTangent x⟩ : TangentBundle (𝓡 1) Circle) :=
  ⟨(Surface.circleFrame x).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm),
    rfl, fun i => by rw [Basis.reindex_apply, Surface.circleFrame_apply]⟩

/-- The trivial double covering of the space of positive tangent vectors of the unit circle
with its counterclockwise orientation is a spin structure on the circle. -/
theorem isSpinStructure_circle :
    IsSpinStructure {v | Surface.circleOrientation.IsPositive v}
      (Prod.fst : ({v | Surface.circleOrientation.IsPositive v} :
        Set (TangentBundle (𝓡 1) Circle)) × Bool → _) :=
  isSpinStructure_fst_setOf_isPositive (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) _

/-- A spin structure on the unit circle with its counterclockwise orientation covers the
velocity of the counterclockwise rotation, and does not cover the velocity of the clockwise
rotation. -/
theorem circleTangent_mem_range_of_isSpinStructure {P : Type} [TopologicalSpace P]
    (p : P → ({v | Surface.circleOrientation.IsPositive v} : Set (TangentBundle (𝓡 1) Circle)))
    (h : IsSpinStructure _ p) (x : Circle) :
    (∃ y, (p y : TangentBundle (𝓡 1) Circle) = ⟨x, Surface.circleTangent x⟩) ∧
      ¬ ∃ y, (p y : TangentBundle (𝓡 1) Circle) = ⟨x, -Surface.circleTangent x⟩ := by
  constructor
  · obtain ⟨y, hy⟩ := surjective_of_isSpinStructure h ⟨_, isPositive_circleTangent x⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    refine neg_notMem_of_isSpinStructure (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) h
      (isPositive_circleTangent x) ?_
    rw [← hy]
    exact (p y).2

/-- The deck automorphism of the trivial spin structure of the oriented unit circle exchanges
the two copies of each positive tangent vector. -/
theorem sheetSwap_circle (x : Circle) (i : Bool) :
    isSpinStructure_circle.isDoubleCovering.sheetSwap
        (⟨⟨x, Surface.circleTangent x⟩, isPositive_circleTangent x⟩, i) =
      (⟨⟨x, Surface.circleTangent x⟩, isPositive_circleTangent x⟩, !i) :=
  sheetSwap_fst _ _ i

end Curve

/-! ### The grading by the eigenspaces of an involution -/

section Grading

variable {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (T : Module.End K V)

/-- The piece of degree `0` is formed by the vectors fixed by `T`. -/
theorem mem_involutionGrading_zero (v : V) : v ∈ T.involutionGrading 0 ↔ T v = v := by
  simp [Module.End.involutionGrading]

/-- The piece of degree `1` is formed by the vectors that `T` sends to their opposites. -/
theorem mem_involutionGrading_one (v : V) : v ∈ T.involutionGrading 1 ↔ T v = -v := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp [Module.End.involutionGrading, h1]

/-- On the piece of degree `i` the endomorphism `T` is multiplication by `(-1) ^ i`: it is the
grading automorphism. -/
theorem apply_eq_of_mem_involutionGrading (i : ZMod 2) (v : V)
    (hv : v ∈ T.involutionGrading i) : T v = (-1 : K) ^ i.val • v :=
  Module.End.mem_eigenspace_iff.1 hv

/-- The two pieces of the grading by an involution are complementary, when `2` is invertible:
the module is the direct sum of its pieces of degrees `0` and `1`. -/
theorem isCompl_involutionGrading [Invertible (2 : K)] (hT : T * T = 1) :
    IsCompl (T.involutionGrading 0) (T.involutionGrading 1) := by
  have hTT : ∀ v, T (T v) = v := fun v => by
    have := congrArg (fun S : Module.End K V => S v) hT
    simpa using this
  have h2 : ∀ v : V, (⅟2 : K) • (v + v) = v := fun v => by
    rw [← two_smul K v, smul_smul, invOf_mul_self, one_smul]
  refine ⟨Submodule.disjoint_def.2 fun v h0 h1 => ?_, Submodule.codisjoint_iff_exists_add_eq.2
    fun v => ⟨(⅟2 : K) • (v + T v), (⅟2 : K) • (v - T v), ?_, ?_, ?_⟩⟩
  · rw [mem_involutionGrading_zero] at h0
    rw [mem_involutionGrading_one, h0] at h1
    have h3 : v + v = 0 := by nth_rewrite 1 [h1]; exact neg_add_cancel v
    rw [← h2 v, h3, smul_zero]
  · rw [mem_involutionGrading_zero, map_smul, map_add, hTT, add_comm]
  · rw [mem_involutionGrading_one, map_smul, map_sub, hTT, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, h2]

/-- For the identity, everything has degree `0`. -/
theorem involutionGrading_one_zero : (1 : Module.End K V).involutionGrading 0 = ⊤ :=
  eq_top_iff.2 fun v _ => (mem_involutionGrading_zero 1 v).2 rfl

/-- For the identity, nothing but zero has degree `1`, when `2` is invertible. -/
theorem involutionGrading_one_one [Invertible (2 : K)] :
    (1 : Module.End K V).involutionGrading 1 = ⊥ := by
  have h := (isCompl_involutionGrading (1 : Module.End K V) (one_mul 1)).disjoint
  rw [involutionGrading_one_zero] at h
  exact top_disjoint.1 h

/-- Replacing the involution by its opposite exchanges the two pieces. -/
theorem involutionGrading_neg (i : ZMod 2) :
    (-T).involutionGrading i = T.involutionGrading (i + 1) := by
  ext v
  fin_cases i
  · change v ∈ (-T).involutionGrading 0 ↔ v ∈ T.involutionGrading 1
    rw [mem_involutionGrading_zero, mem_involutionGrading_one, LinearMap.neg_apply,
      neg_eq_iff_eq_neg]
  · change v ∈ (-T).involutionGrading 1 ↔ v ∈ T.involutionGrading 0
    rw [mem_involutionGrading_zero, mem_involutionGrading_one, LinearMap.neg_apply, neg_inj]

/-- For the exchange of the two coordinates of `K × K`, the piece of degree `0` is formed by the
pairs with equal coordinates. -/
theorem mem_involutionGrading_swap_zero (x : K × K) :
    x ∈ Module.End.involutionGrading ((LinearMap.snd K K K).prod (LinearMap.fst K K K)) 0 ↔
      x.1 = x.2 := by
  rw [mem_involutionGrading_zero]
  constructor
  · intro h
    exact (congrArg Prod.snd h)
  · intro h
    exact Prod.ext h.symm h

/-- For the exchange of the two coordinates of `K × K`, the piece of degree `1` is formed by the
pairs with opposite coordinates. -/
theorem mem_involutionGrading_swap_one (x : K × K) :
    x ∈ Module.End.involutionGrading ((LinearMap.snd K K K).prod (LinearMap.fst K K K)) 1 ↔
      x.1 = -x.2 := by
  rw [mem_involutionGrading_one]
  constructor
  · intro h
    exact (congrArg Prod.snd h)
  · intro h
    refine Prod.ext ?_ h
    change x.2 = -x.1
    rw [h, neg_neg]

/-- For an endomorphism that is not an involution the two pieces need not fill the module:
multiplication by `2` on the rational line has no nonzero vector of either degree. -/
theorem not_isCompl_involutionGrading_two :
    ¬ IsCompl ((2 : Module.End ℚ ℚ).involutionGrading 0)
      ((2 : Module.End ℚ ℚ).involutionGrading 1) := by
  intro h
  have h0 : (2 : Module.End ℚ ℚ).involutionGrading 0 = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    rw [mem_involutionGrading_zero] at hv
    have h1 : (2 : ℚ) * v = v := hv
    rw [Submodule.mem_bot]
    linarith
  have h1 : (2 : Module.End ℚ ℚ).involutionGrading 1 = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    rw [mem_involutionGrading_one] at hv
    have h1 : (2 : ℚ) * v = -v := hv
    rw [Submodule.mem_bot]
    linarith
  have h2 := h.sup_eq_top
  rw [h0, h1, bot_sup_eq] at h2
  exact bot_ne_top h2

end Grading

end Manifold.SpinCoveringTests
