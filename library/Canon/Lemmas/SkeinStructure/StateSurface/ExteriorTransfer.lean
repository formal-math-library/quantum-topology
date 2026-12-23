/-
From the link complement to an adapted exterior.
-/
import Canon.Lemmas.SkeinStructure.StateSurface.BoundaryPaths
import Canon.Lemmas.SkeinStructure.StateSurface.RadialPush

/-!
# The surface in an adapted exterior

For an exterior `E` of a link `L` adapted to a surface `F`, with tubes `ν i`, the tori
`ν i (z, w)`, `‖w‖ = 1`, lie in `E` and meet the surface `S = F ∩ E` in graphs, and properties of
`F` without the link in the complement of the link pass to `S` in `E`: injectivity on fundamental
groups, simple connectivity, and the absence of loops homotopic to powers of a meridian.

## Main results

* `SkeinStructure.exists_boundaryTori`
* `SkeinStructure.pathConnectedSpace_exterior`, `SkeinStructure.simplyConnectedSpace_exterior`
* `SkeinStructure.isPi1Injective_exterior`
* `SkeinStructure.eq_zero_of_homotopic_meridian`
* `SkeinStructure.isBoundaryIncompressibleRel_of_simplyConnected`
-/

open scoped Manifold unitInterval Real
open Metric Set Topology

namespace SkeinStructure

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The boundary tori of an exterior adapted to a surface, the graphs in which they meet it, and
the tubes that they come from. -/
theorem exists_boundaryTori (h : L.IsExteriorAdaptedTo F E) :
    ∃ (ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (u : Fin n → C(Circle, Circle)) (T : Fin n → C(Circle × Circle, E)),
      (∀ i, IsOpenEmbedding (ν i)) ∧ (∀ i, ν i '' {p | p.2 = 0} = range (L i)) ∧
      Pairwise (fun i j => Disjoint (range (ν i)) (range (ν j))) ∧
      (∀ i (z : Circle) (w : ℂ), ‖w‖ ≤ 1 → (ν i (z, w) ∈ F ↔ w = (‖w‖ : ℂ) * (u i z : ℂ))) ∧
      E = (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ ∧
      (∀ i p, (T i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν i (p.1, (p.2 : ℂ))) ∧
      (Function.Injective fun q : Fin n × Circle × Circle => T q.1 q.2) ∧
      ∀ i, T i ⁻¹' (Subtype.val ⁻¹' F) = {p | p.2 = u i p.1} := by
  obtain ⟨ν, hν, hcore, hdisj, hray, rfl⟩ := h
  choose u hu using hray
  have heq : ∀ {i j : Fin n} {a b : Circle × ℂ}, ν i a = ν j b → i = j ∧ a = b := by
    intro i j a b hab
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (hν i).injective hab⟩
    · exact ((disjoint_left.1 (hdisj hij)) (mem_range_self a) (hab ▸ mem_range_self b)).elim
  have hmem : ∀ i (p : Circle × Circle),
      ν i (p.1, (p.2 : ℂ)) ∈ (⋃ j, ν j '' {q | ‖q.2‖ < 1})ᶜ := fun i p hp => by
    obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 hp
    obtain ⟨-, rfl⟩ := heq hqp
    simp [Circle.norm_coe] at hq
  refine ⟨ν, u, fun i => ⟨fun p => ⟨ν i (p.1, (p.2 : ℂ)), hmem i p⟩,
    ((hν i).continuous.comp (by fun_prop)).subtype_mk _⟩, hν, hcore, hdisj, hu, rfl,
    fun i p => rfl, ?_, fun i => ?_⟩
  · rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
    obtain ⟨rfl, hp⟩ := heq (congrArg Subtype.val h)
    obtain ⟨rfl, hb⟩ := Prod.ext_iff.1 hp
    simp only [Circle.coe_inj] at hb
    rw [hb]
  · ext ⟨z, w⟩
    show ν i (z, (w : ℂ)) ∈ F ↔ _
    rw [hu i z w (Circle.norm_coe w).le, Circle.norm_coe, Complex.ofReal_one, one_mul]
    exact Circle.coe_inj

/-- The surface without the link retracts to the surface in the exterior. -/
theorem exists_retraction (h : L.IsExteriorAdaptedTo F E) :
    ∃ (incl : C((Subtype.val ⁻¹' F : Set E), ↥(F \ L.carrier)))
      (r : C(↥(F \ L.carrier), (Subtype.val ⁻¹' F : Set E))),
      (∀ s, (incl s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = (s : E)) ∧
        Function.LeftInverse r incl := by
  obtain ⟨G, -, hG1, hGE, hGF, -⟩ := exists_radialPush h
  refine ⟨⟨fun s => ⟨(s : E), s.2, exterior_subset_compl_carrier h (s : E).2⟩, by fun_prop⟩,
    ⟨fun y => ⟨⟨G (1, ⟨y, y.2.2⟩), hG1 _⟩, hGF 1 ⟨y, y.2.2⟩ y.2.1⟩, by fun_prop⟩,
    fun _ => rfl, fun s => ?_⟩
  refine Subtype.ext (Subtype.ext ?_)
  exact (congrArg Subtype.val
    (hGE 1 ⟨_, exterior_subset_compl_carrier h (s : E).2⟩ (s : E).2) :)

/-- If the surface without the link is path connected, so is the surface in the exterior. -/
theorem pathConnectedSpace_exterior (h : L.IsExteriorAdaptedTo F E)
    [PathConnectedSpace ↥(F \ L.carrier)] : PathConnectedSpace (Subtype.val ⁻¹' F : Set E) := by
  obtain ⟨incl, r, -, hr⟩ := exists_retraction h
  exact hr.surjective.pathConnectedSpace r.continuous

/-- If the surface without the link is simply connected, so is the surface in the exterior. -/
theorem simplyConnectedSpace_exterior (h : L.IsExteriorAdaptedTo F E)
    [SimplyConnectedSpace ↥(F \ L.carrier)] :
    SimplyConnectedSpace (Subtype.val ⁻¹' F : Set E) := by
  obtain ⟨incl, r, -, hr⟩ := exists_retraction h
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨pathConnectedSpace_exterior h, fun {x y} p q => ?_⟩
  have h' := ((SimplyConnectedSpace.paths_homotopic (p.map incl.continuous)
    (q.map incl.continuous)).map r).pathCast (hr x).symm (hr y).symm
  convert h' using 1 <;> exact Path.ext (funext fun t => (hr _).symm)

/-- If the surface without the link injects on fundamental groups into the complement of the link,
then the surface in the exterior is injective on fundamental groups. -/
theorem isPi1Injective_exterior (h : L.IsExteriorAdaptedTo F E)
    (hinj : ∀ y : ↥(F \ L.carrier), Function.Injective (FundamentalGroup.map
      (⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩ : C(↥(F \ L.carrier), ↥L.carrierᶜ)) y)) :
    Manifold3.IsPi1Injective (Subtype.val ⁻¹' F : Set E) := by
  obtain ⟨incl, r, hincl, hr⟩ := exists_retraction h
  let Y : C(↥(F \ L.carrier), ↥L.carrierᶜ) := ⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩
  let j : C(E, ↥L.carrierᶜ) := ⟨fun e => ⟨e, exterior_subset_compl_carrier h e.2⟩, by fun_prop⟩
  intro s a b hab
  induction a using Path.Homotopic.Quotient.ind with
  | mk α =>
  induction b using Path.Homotopic.Quotient.ind with
  | mk β =>
  have hc : ∀ t : (Subtype.val ⁻¹' F : Set E), Y (incl t) = j t := fun t => Subtype.ext (hincl t)
  have hY : ((α.map incl.continuous).map Y.continuous).Homotopic
      ((β.map incl.continuous).map Y.continuous) := by
    have h' := ((Path.Homotopic.Quotient.eq.1 hab).map j).pathCast (hc s) (hc s)
    convert h' using 1 <;> exact Path.ext (funext fun t => hc _)
  have h' := (Path.Homotopic.Quotient.eq.1 (@hinj (incl s)
    (Path.Homotopic.Quotient.mk (α.map incl.continuous))
    (Path.Homotopic.Quotient.mk (β.map incl.continuous))
    (Path.Homotopic.Quotient.eq.2 hY))).map r
  refine Path.Homotopic.Quotient.eq.2 ?_
  have := h'.pathCast (hr s).symm (hr s).symm
  convert this using 1 <;> exact Path.ext (funext fun t => (hr _).symm)

/-- If no loop of the surface without the link is homotopic in the complement of the link to a
non-zero power of a fibre circle of the tube `ν`, then no loop of the surface in the exterior is
homotopic there to a non-zero power of a meridian of its torus `T`. -/
theorem eq_zero_of_homotopic_meridian (h : L.IsExteriorAdaptedTo F E)
    {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {u : C(Circle, Circle)}
    {T : C(Circle × Circle, E)}
    (hT : ∀ p, (T p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (p.1, (p.2 : ℂ)))
    (hgraph : T ⁻¹' (Subtype.val ⁻¹' F) = {p | p.2 = u p.1})
    (hmer : ∀ (j : ℤ) (z : Circle) (y : ↥(F \ L.carrier)) (γ : Path y y)
      (δ : Path (⟨y, y.2.2⟩ : ↥L.carrierᶜ) ⟨y, y.2.2⟩),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (z, (u z : ℂ)) →
      (∀ t, (δ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        ν (z, ((u z * Circle.exp (2 * π * j * t) : Circle) : ℂ))) →
      (γ.map (f := fun y => (⟨y, y.2.2⟩ : ↥L.carrierᶜ)) (by fun_prop)).Homotopic δ → j = 0)
    (j : ℤ) (s : (Subtype.val ⁻¹' F : Set E)) (γ : Path s s) (δ : Path (s : E) s)
    (p : Circle × Circle) (hδ : ∀ t, δ t = T (p.1, p.2 * Circle.exp (2 * π * j * t)))
    (hγδ : (γ.map continuous_subtype_val).Homotopic δ) : j = 0 := by
  obtain ⟨incl, -, hincl, -⟩ := exists_retraction h
  let e : C(E, ↥L.carrierᶜ) := ⟨fun e => ⟨e, exterior_subset_compl_carrier h e.2⟩, by fun_prop⟩
  have hs : (s : E) = T p := by
    rw [← δ.source, hδ]
    simp
  have hp : p.2 = u p.1 := by
    have : p ∈ T ⁻¹' (Subtype.val ⁻¹' F) := by
      show T p ∈ Subtype.val ⁻¹' F
      rw [← hs]
      exact s.2
    rwa [hgraph] at this
  have hc : ∀ x, (⟨incl x, (incl x).2.2⟩ : ↥L.carrierᶜ) = e x := fun x => Subtype.ext (hincl x)
  refine hmer j p.1 (incl s) (γ.map incl.continuous)
    ((δ.map e.continuous).cast (hc s) (hc s)) ?_ (fun t => ?_) ?_
  · rw [hincl, hs, hT, hp]
  · show (δ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [hδ, hT, hp]
  · convert (hγδ.map e).pathCast (hc s) (hc s) using 1
    exact Path.ext (funext fun t => hc _)

/-- A simply connected surface that meets only one torus is boundary incompressible for paths. -/
theorem isBoundaryIncompressibleRel_of_simplyConnected {M : Type*} [TopologicalSpace M]
    {S : Set M} [SimplyConnectedSpace S] (T : C(Circle × Circle, M)) (u : C(Circle, Circle))
    (hS : T ⁻¹' S = {p | p.2 = u p.1}) :
    Manifold3.IsBoundaryIncompressibleRel (range T) S := by
  intro x y α ⟨p, hp⟩ ⟨q, hq⟩ _
  have hgraph : ∀ {p : Circle × Circle} {x : S}, T p = x → p.2 = u p.1 := fun {p x} h => by
    have : p ∈ T ⁻¹' S := by rw [mem_preimage, h]; exact x.2
    rwa [hS] at this
  let γ : C(ℝ, S) := ⟨fun a => ⟨T (Circle.exp a, u (Circle.exp a)), by
    show (Circle.exp a, u (Circle.exp a)) ∈ T ⁻¹' S
    simp [hS]⟩, by fun_prop⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective p.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective q.1
  have hγ : ∀ {c : ℝ} {p : Circle × Circle} {x : S}, Circle.exp c = p.1 → T p = x → γ c = x :=
    fun {c p x} hc h => Subtype.ext (by
      show T (Circle.exp c, u (Circle.exp c)) = x
      rw [hc, ← hgraph h]
      exact h)
  exact ⟨((Path.segment a b).map γ.continuous).cast (hγ ha hp).symm (hγ hb hq).symm,
    fun t => mem_range_self _, SimplyConnectedSpace.paths_homotopic _ _⟩

end SkeinStructure
