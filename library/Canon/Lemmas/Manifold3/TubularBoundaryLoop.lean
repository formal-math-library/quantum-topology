/-
One-sided surfaces: the loop of the tubular boundary that covers a boundary circle twice.
-/
import Canon.Lemmas.Manifold3.BoundaryPush
import Canon.Lemmas.Manifold3.CollapseMap
import Canon.Lemmas.Manifold3.TubularBoundaryBicollar
import Canon.Lemmas.Manifold3.TubularBoundaryCover
import Canon.Lemmas.TopManifold.SubmanifoldPathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The boundary circles of a surface with a boundary-incompressible tubular boundary

Let `S` be a proper surface of a compact 3-manifold `M` and `D` the boundary of a tubular
neighbourhood of `S`, a proper surface that covers `S` twice by the foot map
(`Manifold3.TubularBoundary.proj`).  Suppose that `D` is boundary-incompressible and that every
path of `M` between boundary points can be pushed into the boundary.  For a boundary circle `c`
of `S` whose complement in the boundary of `M` is connected there are two cases.

* The two sheets of `D` over `c` lie in different path components of `D`.  Then the component of
  `S` through `c` has a bicollar, and collapsing the complement of the bicollar gives a map of
  `M` to the circle that is constant on `c` and has no logarithm.
* The two sheets are joined in `D`.  Then the part of `D` over `c` is one circle `κ` on the
  boundary of `M`, which covers `c` twice, so that every map of `M` to the circle has twice the
  degree on `κ` that it has on `c`.

## Main results

* `Manifold3.TubularBoundary.exists_loop_of_path`: the circle `κ` of the second case, from the
  lift of `c` through the foot map.
* `Manifold3.TubularBoundary.degree_comp_loop`: the degrees on `κ` and on `c`.
* `Manifold3.exists_map_circle_or_exists_loop_of_isTubularBoundary`: the dichotomy.
-/

open Set Topology unitInterval

namespace Manifold3.TubularBoundary

variable {M : Type*} [TopologicalSpace M] {S D : Set M} {τ : D → D} {h : D × unitInterval → M}

/-- The feet of a path of `D` that runs on the boundary of the manifold stay in one component of
the part of the surface `S` on the boundary. -/
theorem foot_mem_connectedComponentIn (hh : Continuous h) (hS : range (fun x => h (x, 0)) = S)
    (hbd : ∀ x : D, (x : M) ∈ TopManifold.boundary 3 M → h (x, 0) ∈ TopManifold.boundary 3 M)
    {x y : D} (β : Path x y) (hβ : ∀ t, (β t : M) ∈ TopManifold.boundary 3 M)
    (t : unitInterval) :
    h (β t, 0) ∈ connectedComponentIn (S ∩ TopManifold.boundary 3 M) (h (x, 0)) := by
  have hpre : IsPreconnected (range fun t => h (β t, 0)) :=
    isPreconnected_range (by fun_prop)
  have hx : h (x, 0) ∈ range fun t => h (β t, 0) := ⟨0, by simp⟩
  have hsub : (range fun t => h (β t, 0)) ⊆ S ∩ TopManifold.boundary 3 M := by
    rintro _ ⟨s, rfl⟩
    exact ⟨hS ▸ mem_range_self (β s), hbd _ (hβ s)⟩
  exact hpre.subset_connectedComponentIn hx hsub (mem_range_self t)

/-- **The loop over a boundary circle whose two sheets are joined.**  Let `c` be an embedded
circle of the surface `S`, and suppose that a point `d₀` of the tubular boundary `D` over `c 1` is
joined to the other point `τ d₀` over `c 1` by a path whose feet stay on `c`.  Then there is an
embedded circle `κ` of `D` that covers `c` twice: the foot of `κ z` is `c (z ^ 2)`. -/
theorem exists_loop_of_path [T2Space M] [CompactSpace M] (hDc : IsClosed D) (hτ : Continuous τ)
    (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (c : C(Circle, M)) (hc : Function.Injective c)
    (hcS : ∀ z, c z ∈ S) {d₀ : D} (hd₀ : h (d₀, 0) = c 1) (β : Path d₀ (τ d₀))
    (hβ : ∀ t, h (β t, 0) ∈ range c) :
    ∃ κ : C(Circle, D), Function.Injective κ ∧ ∀ z, h (κ z, 0) = c (z ^ 2) := by
  have hcov : IsCoveringMap (proj h hS) := isCoveringMap_proj hDc hτ hfix hh hcl hinj hS
  have hfib : ∀ {x y : D}, h (x, 0) = h (y, 0) → y = x ∨ y = τ x := fun {x y} hxy =>
    (proj_eq_proj_iff hinj hS).1 (Subtype.ext hxy)
  have hfoot : ∀ x : D, h (τ x, 0) = h (x, 0) := fun x =>
    congrArg Subtype.val (proj_tau hinj hS x)
  -- the lift of the loop `c` from `d₀`
  let Γ : C(ℝ, S) := ⟨fun s => ⟨c (Circle.exp s), hcS _⟩, by fun_prop⟩
  obtain ⟨γ, ⟨hγ0, hγ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts Γ 0 d₀
    (Subtype.ext (by simp [Γ, hd₀]))
  have hlift : ∀ s, h (γ s, 0) = c (Circle.exp s) := fun s =>
    congrArg Subtype.val (congrFun hγ s)
  have hγ2 : γ (2 * Real.pi) = d₀ ∨ γ (2 * Real.pi) = τ d₀ := by
    apply hfib
    rw [hlift, hd₀, Circle.exp_two_pi]
  -- going once around `c` exchanges the two sheets
  have hA : ∀ s, γ (s + 2 * Real.pi) = τ (γ s) := by
    rcases hγ2 with h2 | h2
    · exfalso
      have hper : Function.Periodic γ (2 * Real.pi) := by
        intro s
        have h3 := hcov.eq_of_comp_eq (g₁ := fun s => γ (s + 2 * Real.pi)) (g₂ := γ)
          (by fun_prop) γ.continuous ?_ 0 ?_
        · exact congrFun h3 s
        · funext s
          apply Subtype.ext
          show h (γ (s + 2 * Real.pi), 0) = h (γ s, 0)
          rw [hlift, hlift, Circle.exp_add_two_pi]
        · show γ (0 + 2 * Real.pi) = γ 0
          rw [zero_add, h2, hγ0]
      have hEcl : IsClosed (range γ) := by
        have h3 : range γ = γ '' Icc 0 (2 * Real.pi) := by
          apply Subset.antisymm
          · rintro _ ⟨s, rfl⟩
            obtain ⟨y, hy, hsy⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos s
            exact ⟨y, Ico_subset_Icc_self hy, hsy.symm⟩
          · exact image_subset_range _ _
        rw [h3]
        exact (isCompact_Icc.image γ.continuous).isClosed
      have hEτ : ∀ e ∈ range γ, τ e ∉ range γ := by
        rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
        have h3 : c (Circle.exp s') = c (Circle.exp s) := by
          rw [← hlift, ← hlift, hs', hfoot]
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc h3)
        have h4 : γ s' = γ s := by
          rw [hm]
          exact hper.int_mul m s
        exact hfix (γ s) (by rw [← hs', h4])
      have hβE : ∀ t, β t ∈ range γ ∨ τ (β t) ∈ range γ := by
        intro t
        obtain ⟨z, hz⟩ := hβ t
        obtain ⟨s, rfl⟩ := Circle.exp_surjective z
        rcases hfib ((hlift s).trans hz) with h5 | h5
        · exact Or.inl ⟨s, h5.symm⟩
        · exact Or.inr ⟨s, by rw [h5, tau_tau hfix hinj]⟩
      obtain ⟨t, -, ht1, ht2⟩ := isPreconnected_closed_iff.1 isPreconnected_univ
        (β ⁻¹' range γ) ((fun t => τ (β t)) ⁻¹' range γ) (hEcl.preimage β.continuous)
        (hEcl.preimage (hτ.comp β.continuous)) (fun t _ => hβE t)
        ⟨0, mem_univ _, ⟨0, by rw [hγ0, β.source]⟩⟩
        ⟨1, mem_univ _, ⟨0, by
          show γ 0 = τ (β 1)
          rw [hγ0, β.target, tau_tau hfix hinj]⟩⟩
      exact hEτ _ ht1 ht2
    · intro s
      have h3 := hcov.eq_of_comp_eq (g₁ := fun s => γ (s + 2 * Real.pi)) (g₂ := fun s => τ (γ s))
        (by fun_prop) (hτ.comp γ.continuous) ?_ 0 ?_
      · exact congrFun h3 s
      · funext s
        apply Subtype.ext
        show h (γ (s + 2 * Real.pi), 0) = h (τ (γ s), 0)
        rw [hlift, hfoot, hlift, Circle.exp_add_two_pi]
      · show γ (0 + 2 * Real.pi) = τ (γ 0)
        rw [zero_add, h2, hγ0]
  have hper4 : Function.Periodic γ (4 * Real.pi) := by
    intro s
    have h3 : s + 4 * Real.pi = s + 2 * Real.pi + 2 * Real.pi := by ring
    rw [h3, hA, hA, tau_tau hfix hinj]
  -- the loop: the lift run at double speed
  have hκexp : ∀ θ : ℝ, γ (2 * Complex.arg (Circle.exp θ : ℂ)) = γ (2 * θ) := by
    intro θ
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    rw [hm]
    have h3 : 2 * (θ + m * (2 * Real.pi)) = 2 * θ + m * (4 * Real.pi) := by ring
    rw [h3]
    exact hper4.int_mul m _
  have hκcont : Continuous fun z : Circle => γ (2 * Complex.arg (z : ℂ)) := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
    have h3 : (fun z : Circle => γ (2 * Complex.arg (z : ℂ))) ∘ Circle.exp = fun θ => γ (2 * θ) :=
      funext hκexp
    rw [h3]
    fun_prop
  refine ⟨⟨fun z => γ (2 * Complex.arg (z : ℂ)), hκcont⟩, ?_, ?_⟩
  · intro z z' hzz'
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective z'
    simp only [ContinuousMap.coe_mk] at hzz'
    rw [hκexp, hκexp] at hzz'
    have h7 : c (Circle.exp (2 * θ)) = c (Circle.exp (2 * θ')) := by
      rw [← hlift, ← hlift, hzz']
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc h7)
    rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
    · refine Circle.exp_eq_exp.2 ⟨j, ?_⟩
      push_cast at hm
      linarith
    · exfalso
      have h8 : γ (2 * θ) = τ (γ (2 * θ')) := by
        have h9 : 2 * θ = 2 * θ' + j * (4 * Real.pi) + 2 * Real.pi := by
          push_cast at hm
          linarith
        rw [h9, hA, hper4.int_mul j]
      exact hfix _ (by rw [← h8, hzz'])
  · intro z
    simp only [ContinuousMap.coe_mk]
    rw [hlift, two_mul, Circle.exp_add, Circle.exp_arg, pow_two]

/-- A loop of the tubular boundary `D` whose feet run twice around a loop `c` of the surface has
twice the degree of `c` against every map of the ambient space to the circle. -/
theorem degree_comp_loop (hh : Continuous h) (h1 : ∀ x, h (x, 1) = x) (c : C(Circle, M))
    (κ : C(Circle, D)) (hκ : ∀ z, h (κ z, 0) = c (z ^ 2)) (g : C(M, Circle)) :
    Circle.degree (g.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(D, M)).comp κ)) =
      2 * Circle.degree (g.comp c) := by
  have hhom : ((g.comp c).comp ⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩).Homotopic
      (g.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(D, M)).comp κ)) :=
    ⟨{ toFun := fun p => g (h (κ p.2, p.1))
       continuous_toFun := by fun_prop
       map_zero_left := fun z => by
         show g (h (κ z, 0)) = g (c (z ^ (2 : ℤ)))
         rw [hκ, zpow_ofNat]
       map_one_left := fun z => by
         show g (h (κ z, 1)) = g (κ z)
         rw [h1] }⟩
  rw [← Circle.degree_eq_of_homotopic hhom, Circle.degree_comp, Circle.degree_zpow, mul_comm]

end Manifold3.TubularBoundary

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- **One-sided surfaces and their boundary circles.**  Let `S` be a proper surface of a compact
3-manifold `M`, and `D` the boundary of a tubular neighbourhood of `S`, a proper surface that is
boundary-incompressible; suppose that every path of `M` between boundary points is homotopic,
with fixed end points, to a path in the boundary.  Let `c` be an embedded circle that is a
component of the part of `S` on the boundary of `M`, with connected complement in the boundary.
Then either some map of `M` to the circle is constant on `c` and has no logarithm, or there is
an embedded circle `κ` on the boundary of `M`, disjoint from `c`, on which every map of `M` to
the circle has twice the degree that it has on `c`. -/
theorem exists_map_circle_or_exists_loop_of_isTubularBoundary [T2Space M] [CompactSpace M]
    {S D : Set M} (hSD : IsTubularBoundary S D)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hD : TopManifold.IsProperSubmanifold 3 2 D)
    (hDb : IsBoundaryIncompressible D)
    (hP : ∀ x y : M, x ∈ TopManifold.boundary 3 M → y ∈ TopManifold.boundary 3 M →
      ∀ α : Path x y, ∃ β : Path x y, range β ⊆ TopManifold.boundary 3 M ∧ α.Homotopic β)
    (c : C(Circle, M)) (hc : Function.Injective c)
    (hc1 : c 1 ∈ S ∩ TopManifold.boundary 3 M)
    (hcC : range c = connectedComponentIn (S ∩ TopManifold.boundary 3 M) (c 1))
    (hpre : IsPreconnected (TopManifold.boundary 3 M \ range c)) :
    (∃ f : C(M, Circle), (∀ x ∈ range c, f x = Circle.exp Real.pi) ∧
        ¬ ∃ F : C(M, ℝ), ∀ y, f y = Circle.exp (F y)) ∨
      ∃ κ : C(Circle, M), Function.Injective κ ∧ range κ ⊆ TopManifold.boundary 3 M ∧
        Disjoint (range κ) (range c) ∧
        ∀ g : C(M, Circle), Circle.degree (g.comp κ) = 2 * Circle.degree (g.comp c) := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS', hfr, -⟩ := hSD
  have hbd := TubularBoundary.coe_mem_boundary_iff hS hD hτ hfix hh hcl hinj hS'
  have hcsub : range c ⊆ S ∩ TopManifold.boundary 3 M := hcC ▸ connectedComponentIn_subset _ _
  have hfib : ∀ {x y : D}, h (x, 0) = h (y, 0) → y = x ∨ y = τ x := fun {x y} hxy =>
    (TubularBoundary.proj_eq_proj_iff hinj hS').1 (Subtype.ext hxy)
  have hfoot : ∀ x : D, h (τ x, 0) = h (x, 0) := fun x =>
    congrArg Subtype.val (TubularBoundary.proj_tau hinj hS' x)
  obtain ⟨d₀, hd₀'⟩ := TubularBoundary.surjective_proj (h := h) hS' ⟨c 1, hc1.1⟩
  have hd₀ : h (d₀, 0) = c 1 := congrArg Subtype.val hd₀'
  have hd₀b : (d₀ : M) ∈ TopManifold.boundary 3 M := (hbd d₀).2 (hd₀ ▸ hc1.2)
  have hτd₀b : (τ d₀ : M) ∈ TopManifold.boundary 3 M :=
    (hbd (τ d₀)).2 ((hfoot d₀).trans hd₀ ▸ hc1.2)
  -- the feet of a boundary path of `D` from `d₀` lie on the curve
  have hfeet : ∀ {y : D} (β : Path d₀ y), (∀ t, (β t : M) ∈ TopManifold.boundary 3 M) →
      ∀ t, h (β t, 0) ∈ range c := by
    intro y β hβ t
    rw [hcC, ← hd₀]
    exact TubularBoundary.foot_mem_connectedComponentIn hh hS' (fun x hx => (hbd x).1 hx) β hβ t
  by_cases hj : Joined d₀ (τ d₀)
  · -- the two sheets over the curve are joined: the loop
    right
    obtain ⟨β, hβ⟩ := exists_path_boundary_of_joined hD hDb hP hd₀b hτd₀b hj
    obtain ⟨κ, hκinj, hκ⟩ := TubularBoundary.exists_loop_of_path hD.2.1 hτ hfix hh hcl hinj hS' c
      hc (fun z => (hcsub (mem_range_self z)).1) hd₀ β (hfeet β hβ)
    refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(D, M)).comp κ,
      Subtype.val_injective.comp hκinj, ?_, ?_,
      fun g => TubularBoundary.degree_comp_loop hh h1 c κ hκ g⟩
    · rintro _ ⟨z, rfl⟩
      exact (hbd (κ z)).2 (by rw [hκ]; exact (hcsub (mem_range_self _)).2)
    · rw [disjoint_left]
      rintro _ ⟨z, rfl⟩ hz
      exact disjoint_left.1 (TubularBoundary.disjoint h1 hinj hS') (hcsub hz).1 (κ z).2
  · -- the sheets are separate: the bicollar
    left
    have : LocallyPathConnectedSpace ↥D := hD.locallyPathConnectedSpace
    have : CompactSpace ↥D := isCompact_iff_compactSpace.1 hD.2.1.isCompact
    have hD₀c : IsClopen (pathComponent d₀) := IsClopen.pathComponent d₀
    have hdisj : ∀ x ∈ pathComponent d₀, τ x ∉ pathComponent d₀ := by
      rintro x ⟨γ⟩ ⟨γ'⟩
      exact hj ⟨γ'.trans (γ.map hτ).symm⟩
    obtain ⟨H, hHemb, hH0, hHn, hHends⟩ := TubularBoundary.exists_bicollar hD.2.1 hτ hfix hh hcl h1
      hinj (TubularBoundary.range_foot_subset_interior h1 hinj hfr) hD₀c hdisj
    have hS₀c : IsCompact ((fun x => h (x, 0)) '' pathComponent d₀) :=
      hD₀c.isClosed.isCompact.image (by fun_prop)
    have hx₀ : c 1 ∈ (fun x => h (x, 0)) '' pathComponent d₀ :=
      ⟨d₀, mem_pathComponent_self d₀, hd₀⟩
    -- the curve lies in the sheet
    have hT : IsClosed ((fun x => h (x, 0)) '' (pathComponent d₀ ∪ τ ⁻¹' pathComponent d₀)ᶜ) :=
      ((hD₀c.isOpen.union (hD₀c.isOpen.preimage hτ)).isClosed_compl.isCompact.image
        (by fun_prop)).isClosed
    have hST : S ⊆ (fun x => h (x, 0)) '' pathComponent d₀ ∪
        (fun x => h (x, 0)) '' (pathComponent d₀ ∪ τ ⁻¹' pathComponent d₀)ᶜ := by
      rw [← hS']
      rintro _ ⟨d, rfl⟩
      by_cases hd : d ∈ pathComponent d₀ ∪ τ ⁻¹' pathComponent d₀
      · rcases hd with hd | hd
        · exact Or.inl ⟨d, hd, rfl⟩
        · exact Or.inl ⟨τ d, hd, hfoot d⟩
      · exact Or.inr ⟨d, hd, rfl⟩
    have hdisjST : Disjoint ((fun x => h (x, 0)) '' pathComponent d₀)
        ((fun x => h (x, 0)) '' (pathComponent d₀ ∪ τ ⁻¹' pathComponent d₀)ᶜ) := by
      rw [disjoint_left]
      rintro _ ⟨d, hd, rfl⟩ ⟨d', hd', hdd'⟩
      rcases hfib hdd' with rfl | rfl
      · exact hd' (Or.inl hd)
      · exact hd' (Or.inr hd)
    have hrange : range c ⊆ (fun x => h (x, 0)) '' pathComponent d₀ := by
      intro x hx
      by_contra hxS
      obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 (isPreconnected_range c.continuous)
        _ _ hS₀c.isClosed hT (fun y hy => hST (hcsub hy).1) ⟨c 1, mem_range_self 1, hx₀⟩
        ⟨x, hx, (hST (hcsub hx).1).resolve_left hxS⟩
      exact disjoint_left.1 hdisjST hy1 hy2
    -- the part of the sheet on the boundary is the curve
    have hS₀b : ∀ x ∈ (fun x => h (x, 0)) '' pathComponent d₀,
        x ∈ TopManifold.boundary 3 M → x ∈ range c := by
      rintro _ ⟨d, hd, rfl⟩ hb
      obtain ⟨β, hβ⟩ := exists_path_boundary_of_joined hD hDb hP hd₀b ((hbd d).2 hb) hd
      simpa using hfeet β hβ 1
    have hB : IsPreconnected (TopManifold.boundary 3 M \
        (fun x => h (x, 0)) '' pathComponent d₀) := by
      have h3 : TopManifold.boundary 3 M \ (fun x => h (x, 0)) '' pathComponent d₀ =
          TopManifold.boundary 3 M \ range c := by
        ext x
        constructor
        · rintro ⟨hxb, hx⟩
          exact ⟨hxb, fun hxc => hx (hrange hxc)⟩
        · rintro ⟨hxb, hx⟩
          exact ⟨hxb, fun hxS => hx (hS₀b x hxS hxb)⟩
      rw [h3]
      exact hpre
    have he : (⟨h (d₀, 0), mem_image_of_mem _ (mem_pathComponent_self d₀)⟩ :
        ↥((fun x => h (x, 0)) '' pathComponent d₀)) = ⟨c 1, hx₀⟩ := Subtype.ext hd₀
    obtain ⟨f, hf, hno⟩ := exists_map_circle_of_bicollar hS₀c H hHemb hH0 hHn hB ⟨c 1, hx₀⟩
      (by rw [← he, (hHends d₀ (mem_pathComponent_self d₀)).1]; exact hd₀b)
      (by rw [← he, (hHends d₀ (mem_pathComponent_self d₀)).2]; exact hτd₀b)
    exact ⟨f, fun x hx => hf x (hrange hx), hno⟩

end Manifold3
