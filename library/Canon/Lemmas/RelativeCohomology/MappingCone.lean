/-
The exact sequence of the reduced mapping cone in singular cohomology.
-/
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.RelativeCohomology.Collapse
import Canon.Lemmas.Topology.MappingConeDeformation

/-!
# The exact sequence of the mapping cone

Let `g : X → Y` be a map of pointed spaces, where the base point `x₀` of `X` is closed and has
an open neighbourhood `V` which a deformation of `X`, fixing `x₀` and mapping `V` into itself,
contracts to `x₀`.  Let `C` be the reduced mapping cone of `g` and `j : Y → C` the inclusion.
Then there are homomorphisms `Δ : H^n(X, x₀) → H^(n + 1)(C, *)` such that the sequence

`H^n(C, *) → H^n(Y, y₀) → H^n(X, x₀) → H^(n + 1)(C, *) → H^(n + 1)(Y, y₀)`

of `j^*`, `g^*`, `Δ` and `j^*` is exact, and `j^*` is injective in degree `0`.

The sequence is the exact sequence of the triple `(C, Y, *)`.  The cohomology of `(C, Y)` in
degree `n + 1` is identified with `H^n(X, x₀)` through the neighbourhood `W` of `Y` in `C`,
the cylinder `X × [0, 1]` relative to its part `N` near the ends, and the bottom of the
cylinder; the naturality of the connecting homomorphism, for the inclusion of `(Y, *)` in
`(W, W₁)` and for the map of `(N, N₁)` to `(W, W₁)`, identifies the connecting homomorphism of
the triple with `g^*`.

## Main results

* `AlgebraicTopology.relativeCohomology.exists_mappingCone_exact`: the exact sequence.
* `AlgebraicTopology.relativeCohomology.mappingCone_of_concentrated`: if the cohomology of `X`
  and of `Y` lies in one degree `k`, the cohomology of the cone is the kernel of `g^*` in
  degree `k`, its cokernel in degree `k + 1`, and zero in the other degrees.
-/

universe u v w

open unitInterval Topology

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cohomology in degree `0` of the mapping cone relative to the image of `Y` vanishes:
every point of the cone is joined to a point of `Y` by a path. -/
theorem relativeCohomology.subsingleton_mappingCone_zero (g : X → Y) (x₀ : X) (y₀ : Y) :
    Subsingleton (relativeCohomology R (MappingCone g x₀ y₀) A
      (Set.range (MappingCone.incl g x₀ y₀)) 0) := by
  refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
  rw [mem_relativeCoboundaries_zero_iff]
  funext τ
  obtain ⟨z, rfl⟩ := SingularSimplex.exists_vertexAt τ
  induction z using MappingCone.ind with
  | hcell p =>
    obtain ⟨x, t⟩ := p
    -- the path from the bottom along the segment over `x`
    let γ : Path ((x, 0) : X × I) (x, t) :=
      { toFun := fun s => (x, s * t)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hcoc := singularCoboundary_zero_ofPath (R := R) φ
      (γ.map (MappingCone.continuous_cell (g := g) (x₀ := x₀) (y₀ := y₀)))
    rw [show singularCoboundary R _ A 0 φ = 0 from hφ.2, Pi.zero_apply] at hcoc
    have hzero : φ (SingularSimplex.vertexAt (MappingCone.cell g x₀ y₀ (x, 0))) = 0 :=
      relativeCochains_zero_vertexAt hφ.1 ⟨g x, (MappingCone.cell_zero x).symm⟩
    rw [hzero, sub_zero] at hcoc
    exact hcoc.symm
  | hincl y => exact relativeCochains_zero_vertexAt hφ.1 ⟨y, rfl⟩

/-- **The exact sequence of the mapping cone.**  Let `g : X → Y` be a continuous map with
`g x₀ = y₀`, where `x₀` is a closed point with an open neighbourhood `V` which a deformation
`h` of `X`, fixing `x₀` and mapping `V` into itself, contracts to `x₀`.  Then there are
homomorphisms `Δ` from the cohomology of `(X, x₀)` in degree `n` to the cohomology of the
reduced mapping cone of `g`, relative to its base point, in degree `n + 1`, such that: a class
of `(Y, y₀)` is pulled back to zero by `g` exactly when it is the restriction of a class of
the cone; a class of `(X, x₀)` is sent to zero by `Δ` exactly when it is pulled back from
`(Y, y₀)`; a class of the cone in degree `n + 1` restricts to zero on `Y` exactly when it is
in the image of `Δ`; and the restriction to `Y` is injective in degree `0`. -/
theorem relativeCohomology.exists_mappingCone_exact (g : C(X, Y)) {x₀ : X} {y₀ : Y}
    (hg : g x₀ = y₀) (hcl : IsClosed ({x₀} : Set X)) {V : Set X} (hVo : IsOpen V) (hV : x₀ ∈ V)
    (h : C(I × X, X)) (h0 : ∀ x, h (0, x) = x) (hpt : ∀ t, h (t, x₀) = x₀)
    (hVV : ∀ t, ∀ x ∈ V, h (t, x) ∈ V) (h1 : ∀ x ∈ V, h (1, x) = x₀)
    (hgm : Set.MapsTo g {x₀} {y₀})
    (hjm : Set.MapsTo (MappingCone.inclMap g x₀ y₀) {y₀} {MappingCone.base g x₀ y₀}) :
    ∃ Δ : ∀ n : ℕ, relativeCohomology R X A {x₀} n →ₗ[R]
        relativeCohomology R (MappingCone g x₀ y₀) A {MappingCone.base g x₀ y₀} (n + 1),
      (∀ (n : ℕ) (d : relativeCohomology R Y A {y₀} n),
        relativeCohomology.map R A n g hgm d = 0 ↔
          ∃ c, relativeCohomology.map R A n (MappingCone.inclMap g x₀ y₀) hjm c = d) ∧
      (∀ (n : ℕ) (e : relativeCohomology R X A {x₀} n),
        Δ n e = 0 ↔ ∃ d, relativeCohomology.map R A n g hgm d = e) ∧
      (∀ (n : ℕ) (c : relativeCohomology R (MappingCone g x₀ y₀) A
          {MappingCone.base g x₀ y₀} (n + 1)),
        relativeCohomology.map R A (n + 1) (MappingCone.inclMap g x₀ y₀) hjm c = 0 ↔
          ∃ e, Δ n e = c) ∧
      Function.Injective
        (relativeCohomology.map R A 0 (MappingCone.inclMap g x₀ y₀) hjm) := by
  -- the subsets of the cone and of the cylinder
  let J : Set (MappingCone g x₀ y₀) := Set.range (MappingCone.incl g x₀ y₀)
  let W : Set (MappingCone g x₀ y₀) := MappingCone.ends g x₀ y₀ V
  let W₁ : Set (MappingCone g x₀ y₀) := MappingCone.upper g x₀ y₀ V
  have hJcl : IsClosed J := MappingCone.isClosed_range_incl hg hcl
  have hWo : IsOpen W := MappingCone.isOpen_ends hg hVo hV
  have hJW : J ⊆ W := MappingCone.range_incl_subset_ends
  have hbJ : ({MappingCone.base g x₀ y₀} : Set (MappingCone g x₀ y₀)) ⊆ J := by
    rintro _ rfl
    exact ⟨y₀, rfl⟩
  obtain ⟨K, hK0, hKi, hKW, hK1, hK1u⟩ :=
    MappingCone.exists_deformation (g := g) (y₀ := y₀) h h0 hpt hVV h1
  -- the cohomology of `(C, W)` is that of `(C, J)`
  have hWJ : ∀ k, Subsingleton (relativeCohomology R ↥W A (Subtype.val ⁻¹' J) k) := fun k =>
    relativeCohomology.subsingleton_of_homotopy R A k
      ⟨fun z => ⟨K (z.1, z.2.1), hKW z.1 _ z.2.2⟩, by fun_prop⟩
      (fun w => Subtype.ext (hK0 w))
      (fun s w hw => by
        obtain ⟨y, hy⟩ := hw
        change K (s, (w : MappingCone g x₀ y₀)) ∈ J
        rw [← hy, hKi]
        exact ⟨y, rfl⟩)
      (fun w => hK1 _ w.2)
  have hidJW : Set.MapsTo (ContinuousMap.id (MappingCone g x₀ y₀)) J W := hJW
  have b₁ := fun n : ℕ => relativeCohomology.bijective_map_id_of_subsingleton R A hWJ n hidJW
  -- the cohomology of `(C, W)` is that of the cylinder relative to its ends
  let q : C(X × I, MappingCone g x₀ y₀) := MappingCone.cellMap g x₀ y₀
  have hpre : q ⁻¹' W = cylinderEnds V :=
    Set.ext fun p => MappingCone.cell_mem_ends_iff hg hV p
  have hmq : Set.MapsTo q (cylinderEnds V) W :=
    fun p hp => (MappingCone.cell_mem_ends_iff hg hV p).2 hp
  have b₂ := fun n : ℕ =>
    relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage_of_eq R A q hJcl
      (by rw [hWo.interior_eq]; exact hJW)
      (MappingCone.isHomeomorph_restrictPreimage_cell hg hcl) n hpre hmq
  have b₃ := fun n : ℕ =>
    relativeCohomology.bijective_connecting_cylinderUpper R A (x₀ := x₀) hV n
  have b₄ := fun n : ℕ =>
    relativeCohomology.bijective_map_cylinderBottom R A hVo h h0 hpt hVV h1 n
  -- the homeomorphism of `Y` with its image
  let e := (MappingCone.isClosedEmbedding_incl hg g.continuous hcl).isEmbedding.toHomeomorph
  let j' : C(Y, ↥J) := ⟨e, e.continuous⟩
  let r : C(↥J, Y) := ⟨e.symm, e.symm.continuous⟩
  have hj' : ∀ y, (j' y : MappingCone g x₀ y₀) = MappingCone.incl g x₀ y₀ y := fun _ => rfl
  have hj'm : Set.MapsTo j' {y₀} (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) := by
    intro y hy
    change (j' y : MappingCone g x₀ y₀) = _
    rw [show y = y₀ from hy]
    exact hj' y₀
  have hrm : Set.MapsTo r (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) {y₀} := by
    intro w hw
    have hw' : w = e y₀ := Subtype.ext hw
    change e.symm w = y₀
    rw [hw', e.symm_apply_apply]
  have b₅ := fun n : ℕ => relativeCohomology.bijective_map_of_inverse R A n j' r hj'm hrm
    (ContinuousMap.ext fun y => e.symm_apply_apply y)
    (ContinuousMap.ext fun w => e.apply_symm_apply w)
  -- the maps of pairs
  let ιJ : C(↥J, MappingCone g x₀ y₀) := (ContinuousMap.id (MappingCone g x₀ y₀)).restrict J
  let ιJW : C(↥J, ↥W) := ⟨Set.inclusion hJW, continuous_inclusion hJW⟩
  let qN : C(↥(cylinderEnds V), ↥W) := ⟨fun p => ⟨q p.1, hmq p.2⟩, by fun_prop⟩
  let ρ : C(↥W, ↥J) := ⟨fun w => ⟨K (1, w.1), hK1 _ w.2⟩, by fun_prop⟩
  have hιJm : Set.MapsTo ιJ (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀})
      {MappingCone.base g x₀ y₀} := fun _ hw => hw
  have hιJWm : Set.MapsTo ιJW (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀})
      (Subtype.val ⁻¹' W₁) := by
    intro w hw
    change (w : MappingCone g x₀ y₀) ∈ W₁
    rw [show (w : MappingCone g x₀ y₀) = MappingCone.base g x₀ y₀ from hw]
    exact MappingCone.base_mem_upper
  have hρm : Set.MapsTo ρ (Subtype.val ⁻¹' W₁)
      (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) := fun w hw => hK1u _ hw
  have hqNm : Set.MapsTo qN (Subtype.val ⁻¹' cylinderUpper V x₀) (Subtype.val ⁻¹' W₁) :=
    fun p hp => ⟨p.1, hp, rfl⟩
  -- the restriction from `(W, W₁)` to `(J, *)` is surjective
  have hρι : ρ.comp ιJW = ContinuousMap.id ↥J := by
    refine ContinuousMap.ext fun w => Subtype.ext ?_
    obtain ⟨_, y, rfl⟩ := w
    exact hKi 1 y
  have hριm : Set.MapsTo (ρ.comp ιJW) (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀})
      (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) := fun _ hw => hρm (hιJWm hw)
  have hidm : Set.MapsTo (ContinuousMap.id ↥J) (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀})
      (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) := fun _ hw => hw
  have hr₁ : ∀ n : ℕ, Function.Surjective (relativeCohomology.map R A n ιJW hιJWm) := by
    intro n d
    refine ⟨relativeCohomology.map R A n ρ hρm d, ?_⟩
    rw [← LinearMap.comp_apply, ← relativeCohomology.map_comp R A n ρ ιJW hρm hιJWm hριm,
      relativeCohomology.map_congr R A n hριm hidm hρι,
      relativeCohomology.map_id, LinearMap.id_apply]
  -- the two squares of connecting homomorphisms
  have nat₁ : ∀ (n : ℕ) (w : relativeCohomology R ↥W A (Subtype.val ⁻¹' W₁) n),
      relativeCohomology.map R A (n + 1) (ContinuousMap.id (MappingCone g x₀ y₀)) hidJW
          (relativeCohomology.connecting R A W (Subtype.val ⁻¹' W₁) n w) =
        relativeCohomology.connecting R A J (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) n
          (relativeCohomology.map R A n ιJW hιJWm w) := fun n w =>
    relativeCohomology.map_connecting R A (ContinuousMap.id (MappingCone g x₀ y₀)) hidJW ιJW
      (fun _ => rfl) hιJWm n w
  have nat₂ : ∀ (n : ℕ) (w : relativeCohomology R ↥W A (Subtype.val ⁻¹' W₁) n),
      relativeCohomology.map R A (n + 1) q hmq
          (relativeCohomology.connecting R A W (Subtype.val ⁻¹' W₁) n w) =
        relativeCohomology.connecting R A (cylinderEnds V)
          (Subtype.val ⁻¹' cylinderUpper V x₀) n
          (relativeCohomology.map R A n qN hqNm w) := fun n w =>
    relativeCohomology.map_connecting R A q hmq qN (fun _ => rfl) hqNm n w
  -- the identification of the cohomology of `(C, J)` with that of `(X, x₀)`
  let Θ : ∀ n : ℕ, relativeCohomology R (MappingCone g x₀ y₀) A J (n + 1) ≃ₗ[R]
      relativeCohomology R X A {x₀} n := fun n =>
    (LinearEquiv.ofBijective _ (b₁ (n + 1))).symm.trans
      ((LinearEquiv.ofBijective _ (b₂ (n + 1))).trans
        ((LinearEquiv.ofBijective _ (b₃ n)).symm.trans (LinearEquiv.ofBijective _ (b₄ n))))
  have key : ∀ (n : ℕ) (d' : relativeCohomology R ↥J A
      (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) n),
      Θ n (relativeCohomology.connecting R A J
        (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) n d') =
      relativeCohomology.map R A n g hgm (relativeCohomology.map R A n j' hj'm d') := by
    intro n d'
    obtain ⟨w, rfl⟩ := hr₁ n d'
    rw [← nat₁]
    have h₁ : (LinearEquiv.ofBijective _ (b₁ (n + 1))).symm
        (relativeCohomology.map R A (n + 1) (ContinuousMap.id (MappingCone g x₀ y₀)) hidJW
          (relativeCohomology.connecting R A W (Subtype.val ⁻¹' W₁) n w)) =
        relativeCohomology.connecting R A W (Subtype.val ⁻¹' W₁) n w :=
      (LinearEquiv.ofBijective _ (b₁ (n + 1))).symm_apply_apply _
    have h₃ : (LinearEquiv.ofBijective _ (b₃ n)).symm
        (relativeCohomology.connecting R A (cylinderEnds V)
          (Subtype.val ⁻¹' cylinderUpper V x₀) n
          (relativeCohomology.map R A n qN hqNm w)) =
        relativeCohomology.map R A n qN hqNm w :=
      (LinearEquiv.ofBijective _ (b₃ n)).symm_apply_apply _
    have hcomp : qN.comp (cylinderBottom V) = ιJW.comp (j'.comp g) := by
      refine ContinuousMap.ext fun x => Subtype.ext ?_
      exact MappingCone.cell_zero x
    have hm₁ : Set.MapsTo (qN.comp (cylinderBottom V)) {x₀} (Subtype.val ⁻¹' W₁) :=
      fun _ hx => hqNm (mapsTo_cylinderBottom V x₀ hx)
    have hm₂ : Set.MapsTo (j'.comp g) {x₀} (Subtype.val ⁻¹' {MappingCone.base g x₀ y₀}) :=
      fun _ hx => hj'm (hgm hx)
    have hm₃ : Set.MapsTo (ιJW.comp (j'.comp g)) {x₀} (Subtype.val ⁻¹' W₁) :=
      fun _ hx => hιJWm (hm₂ hx)
    have hL : relativeCohomology.map R A n (cylinderBottom V) (mapsTo_cylinderBottom V x₀)
        (relativeCohomology.map R A n qN hqNm w) =
        relativeCohomology.map R A n (qN.comp (cylinderBottom V)) hm₁ w := by
      rw [relativeCohomology.map_comp R A n qN (cylinderBottom V) hqNm
        (mapsTo_cylinderBottom V x₀) hm₁]
      rfl
    have hR : relativeCohomology.map R A n g hgm (relativeCohomology.map R A n j' hj'm
        (relativeCohomology.map R A n ιJW hιJWm w)) =
        relativeCohomology.map R A n (ιJW.comp (j'.comp g)) hm₃ w := by
      rw [relativeCohomology.map_comp R A n ιJW (j'.comp g) hιJWm hm₂ hm₃,
        relativeCohomology.map_comp R A n j' g hj'm hgm hm₂]
      rfl
    change (LinearEquiv.ofBijective _ (b₄ n)) ((LinearEquiv.ofBijective _ (b₃ n)).symm
      ((LinearEquiv.ofBijective _ (b₂ (n + 1)))
        ((LinearEquiv.ofBijective _ (b₁ (n + 1))).symm _))) = _
    rw [h₁]
    simp only [LinearEquiv.ofBijective_apply]
    rw [nat₂, h₃, hL, hR]
    exact congrArg (fun f => f w) (relativeCohomology.map_congr R A n hm₁ hm₃ hcomp)
  -- the restriction to `Y` factors through the restriction to `J`
  have hidbJ : Set.MapsTo (ContinuousMap.id (MappingCone g x₀ y₀))
      {MappingCone.base g x₀ y₀} J := hbJ
  have hfac : ∀ (n : ℕ) (c : relativeCohomology R (MappingCone g x₀ y₀) A
      {MappingCone.base g x₀ y₀} n),
      relativeCohomology.map R A n (MappingCone.inclMap g x₀ y₀) hjm c =
        relativeCohomology.map R A n j' hj'm (relativeCohomology.map R A n ιJ hιJm c) := by
    intro n c
    have hm : Set.MapsTo (ιJ.comp j') {y₀} {MappingCone.base g x₀ y₀} :=
      fun _ hy => hιJm (hj'm hy)
    rw [← LinearMap.comp_apply, ← relativeCohomology.map_comp R A n ιJ j' hιJm hj'm hm]
    exact congrArg (fun f => f c) (relativeCohomology.map_congr R A n hjm hm rfl)
  refine ⟨fun n => (relativeCohomology.map R A (n + 1)
    (ContinuousMap.id (MappingCone g x₀ y₀)) hidbJ).comp (Θ n).symm.toLinearMap,
    fun n d => ⟨fun hd => ?_, ?_⟩, fun n e => ⟨fun he => ?_, ?_⟩,
    fun n c => ⟨fun hc => ?_, ?_⟩, ?_⟩
  · obtain ⟨d', rfl⟩ := (b₅ n).2 d
    rw [← key, LinearEquiv.map_eq_zero_iff] at hd
    obtain ⟨c, hc⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero R A n
      hbJ hιJm d' hd
    exact ⟨c, by rw [hfac, hc]⟩
  · rintro ⟨c, rfl⟩
    rw [hfac, ← key, relativeCohomology.connecting_map_restrict, map_zero]
  · have he' : relativeCohomology.map R A (n + 1) (ContinuousMap.id (MappingCone g x₀ y₀))
        hidbJ ((Θ n).symm e) = 0 := he
    obtain ⟨d', hd'⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R A n
      hidbJ ((Θ n).symm e) he'
    refine ⟨relativeCohomology.map R A n j' hj'm d', ?_⟩
    rw [← key, hd', LinearEquiv.apply_symm_apply]
  · rintro ⟨d, rfl⟩
    obtain ⟨d', rfl⟩ := (b₅ n).2 d
    rw [← key]
    change relativeCohomology.map R A (n + 1) (ContinuousMap.id (MappingCone g x₀ y₀))
      hidbJ ((Θ n).symm (Θ n _)) = 0
    rw [LinearEquiv.symm_apply_apply, relativeCohomology.map_id_connecting]
  · rw [hfac] at hc
    have hc' : relativeCohomology.map R A (n + 1) ιJ hιJm c = 0 :=
      (b₅ (n + 1)).1 (hc.trans (map_zero _).symm)
    obtain ⟨c', hc''⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A
      (n + 1) hidbJ hιJm c hc'
    refine ⟨Θ n c', ?_⟩
    change relativeCohomology.map R A (n + 1) (ContinuousMap.id (MappingCone g x₀ y₀))
      hidbJ ((Θ n).symm (Θ n c')) = c
    rw [LinearEquiv.symm_apply_apply, hc'']
  · rintro ⟨e, rfl⟩
    rw [hfac]
    change relativeCohomology.map R A (n + 1) j' hj'm
      (relativeCohomology.map R A (n + 1) ιJ hιJm
        (relativeCohomology.map R A (n + 1) (ContinuousMap.id (MappingCone g x₀ y₀))
          hidbJ ((Θ n).symm e))) = 0
    rw [relativeCohomology.map_restrict_map_id, map_zero]
  · rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hfac] at hc
    have hc' : relativeCohomology.map R A 0 ιJ hιJm c = 0 :=
      (b₅ 0).1 (hc.trans (map_zero _).symm)
    obtain ⟨c', rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A
      0 hidbJ hιJm c hc'
    have := relativeCohomology.subsingleton_mappingCone_zero R A g x₀ y₀
    rw [Subsingleton.elim c' 0, map_zero]

/-- **The mapping cone of a map of spaces with cohomology in one degree.**  Under the
hypotheses of the exact sequence of the mapping cone, let the cohomology of `(X, x₀)` and of
`(Y, y₀)` vanish outside the degree `k`.  Then the cohomology of the reduced mapping cone of
`g`, relative to its base point, vanishes outside the degrees `k` and `k + 1`; in degree `k` it
is the kernel of `g^* : H^k(Y, y₀) → H^k(X, x₀)`, and in degree `k + 1` it is the cokernel. -/
theorem relativeCohomology.mappingCone_of_concentrated (g : C(X, Y)) {x₀ : X} {y₀ : Y}
    (hg : g x₀ = y₀) (hcl : IsClosed ({x₀} : Set X)) {V : Set X} (hVo : IsOpen V) (hV : x₀ ∈ V)
    (h : C(I × X, X)) (h0 : ∀ x, h (0, x) = x) (hpt : ∀ t, h (t, x₀) = x₀)
    (hVV : ∀ t, ∀ x ∈ V, h (t, x) ∈ V) (h1 : ∀ x ∈ V, h (1, x) = x₀)
    (hgm : Set.MapsTo g {x₀} {y₀}) (k : ℕ)
    (hX : ∀ m, m ≠ k → Subsingleton (relativeCohomology R X A {x₀} m))
    (hY : ∀ m, m ≠ k → Subsingleton (relativeCohomology R Y A {y₀} m)) :
    (∀ m, m ≠ k → m ≠ k + 1 → Subsingleton (relativeCohomology R (MappingCone g x₀ y₀) A
      {MappingCone.base g x₀ y₀} m)) ∧
    Nonempty (relativeCohomology R (MappingCone g x₀ y₀) A {MappingCone.base g x₀ y₀} k ≃ₗ[R]
      LinearMap.ker (relativeCohomology.map R A k g hgm)) ∧
    Nonempty (relativeCohomology R (MappingCone g x₀ y₀) A {MappingCone.base g x₀ y₀}
        (k + 1) ≃ₗ[R]
      (relativeCohomology R X A {x₀} k ⧸ LinearMap.range (relativeCohomology.map R A k g hgm)))
    := by
  have hjm : Set.MapsTo (MappingCone.inclMap g x₀ y₀) {y₀} {MappingCone.base g x₀ y₀} := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy ⊢
    rw [hy]
    rfl
  obtain ⟨Δ, hP2, hP3, hP1, hP0⟩ := relativeCohomology.exists_mappingCone_exact R A g hg hcl
    hVo hV h h0 hpt hVV h1 hgm hjm
  -- the restriction to `Y` is injective in every degree other than `k + 1`
  have hinj : ∀ m, m ≠ k + 1 → Function.Injective
      (relativeCohomology.map R A m (MappingCone.inclMap g x₀ y₀) hjm) := by
    intro m hm
    cases m with
    | zero => exact hP0
    | succ n =>
      rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨e, rfl⟩ := (hP1 n c).1 hc
      have := hX n fun hn => hm (by rw [hn])
      rw [Subsingleton.elim e 0, map_zero]
  refine ⟨fun m hmk hmk1 => ⟨fun a b => hinj m hmk1 ?_⟩, ?_, ?_⟩
  · have := hY m hmk
    exact Subsingleton.elim _ _
  · have hmem : ∀ c, relativeCohomology.map R A k (MappingCone.inclMap g x₀ y₀) hjm c ∈
        LinearMap.ker (relativeCohomology.map R A k g hgm) := fun c =>
      LinearMap.mem_ker.2 ((hP2 k _).2 ⟨c, rfl⟩)
    refine ⟨LinearEquiv.ofBijective
      ((relativeCohomology.map R A k (MappingCone.inclMap g x₀ y₀) hjm).codRestrict _ hmem)
      ⟨fun a b hab => hinj k (Nat.ne_of_lt (Nat.lt_succ_self k)) (congrArg Subtype.val hab),
        fun d => ?_⟩⟩
    obtain ⟨c, hc⟩ := (hP2 k d.1).1 (LinearMap.mem_ker.1 d.2)
    exact ⟨c, Subtype.ext hc⟩
  · have hsurj : Function.Surjective (Δ k) := by
      intro c
      have := hY (k + 1) (Nat.succ_ne_self k)
      exact (hP1 k c).1 (Subsingleton.elim _ _)
    have hker : LinearMap.range (relativeCohomology.map R A k g hgm) = LinearMap.ker (Δ k) := by
      ext e
      rw [LinearMap.mem_range, LinearMap.mem_ker, hP3]
    exact ⟨((Submodule.quotEquivOfEq _ _ hker).trans
      ((Δ k).quotKerEquivOfSurjective hsurj)).symm⟩

end AlgebraicTopology
