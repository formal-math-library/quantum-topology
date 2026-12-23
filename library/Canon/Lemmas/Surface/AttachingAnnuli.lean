/-
Annuli with the same cores are isotopic.
-/
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.AnnulusCollar
import Canon.Lemmas.Surface.BandIsotopy
import Canon.Lemmas.Topology.LowSpheres

/-!
# Annuli with the same cores

The attaching regions of two-handles on a surface are annuli, the product of the circle and the
interval `[-1, 1]`.  Two families of disjoint annuli in the interior of an oriented surface with the
same cores are carried onto each other by an isotopy of the surface, up to the order of the annuli
and their parametrisations.

## Main results

* `Surface.exists_isotopy_annuli`
-/

open Metric Set Topology
open scoped ContDiff Manifold

namespace Surface

/-- A homeomorphism of products of discrete and connected spaces permutes the components. -/
private theorem exists_components {ι κ A A' : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace κ] [DiscreteTopology κ] [TopologicalSpace A] [TopologicalSpace A']
    [ConnectedSpace A] [ConnectedSpace A'] (g : ι × A ≃ₜ κ × A') :
    ∃ (e : ι ≃ κ) (f : ι → A ≃ₜ A'), ∀ i a, g (i, a) = (e i, f i a) := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨a₁⟩ := (inferInstance : Nonempty A')
  have h1 : ∀ i a b, (g (i, a)).1 = (g (i, b)).1 := fun i a b =>
    PreconnectedSpace.constant inferInstance (f := fun a => (g (i, a)).1) (by fun_prop)
  have h2 : ∀ k a b, (g.symm (k, a)).1 = (g.symm (k, b)).1 := fun k a b =>
    PreconnectedSpace.constant inferInstance (f := fun a => (g.symm (k, a)).1) (by fun_prop)
  let e : ι ≃ κ :=
    { toFun := fun i => (g (i, a₀)).1
      invFun := fun k => (g.symm (k, a₁)).1
      left_inv := fun i => by
        dsimp only
        rw [h2 _ a₁ (g (i, a₀)).2, Prod.mk.eta, g.symm_apply_apply]
      right_inv := fun k => by
        dsimp only
        rw [h1 _ a₀ (g.symm (k, a₁)).2, Prod.mk.eta, g.apply_symm_apply] }
  have he : ∀ i a, g (i, a) = (e i, (g (i, a)).2) := fun i a => Prod.ext (h1 i a a₀) rfl
  have he' : ∀ i a, g.symm (e i, a) = (i, (g.symm (e i, a)).2) := fun i a =>
    Prod.ext ((h2 _ a a₁).trans (e.symm_apply_apply i)) rfl
  exact ⟨e, fun i =>
    { toFun := fun a => (g (i, a)).2
      invFun := fun a => (g.symm (e i, a)).2
      left_inv := fun a => by
        dsimp only
        rw [← he, g.symm_apply_apply]
      right_inv := fun a => by
        dsimp only
        rw [← he', g.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, he⟩

variable {S : Type*} [TopologicalSpace S] {n : ℕ}
  {φ : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1 → S}
  {c : (Fin n × Circle) × ℝ → S}

/-- The points off the ends of the annuli are the inner points. -/
private theorem mem_interior_range_iff (hc : IsOpenEmbedding c)
    (h : ∀ i p, φ i p = c ((i, Circle.homeomorphSphere.symm p.1), p.2)) (i : Fin n)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1) :
    φ i p ∈ interior (c '' (univ ×ˢ Icc (-1) 1)) ↔ ‖(p.2 : ℝ)‖ < 1 := by
  rw [h, ← mem_preimage, hc.isOpenMap.preimage_interior_eq_interior_preimage hc.continuous,
    preimage_image_eq _ hc.injective, interior_prod_eq, interior_univ, interior_Icc, mem_prod,
    mem_Ioo, ← abs_lt]
  exact and_iff_right trivial

omit [TopologicalSpace S] in
/-- The annuli fill the closed band of their bicollar. -/
private theorem range_eq_band
    (h : ∀ i p, φ i p = c ((i, Circle.homeomorphSphere.symm p.1), p.2)) :
    (range fun a : Fin n × _ => φ a.1 a.2) = c '' (univ ×ˢ Icc (-1) 1) := by
  ext x
  constructor
  · rintro ⟨⟨i, p⟩, rfl⟩
    exact ⟨_, ⟨trivial, abs_le.1 (mem_closedBall_zero_iff.1 p.2.2)⟩, (h i p).symm⟩
  · rintro ⟨⟨⟨i, z⟩, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(i, (Circle.homeomorphSphere z, ⟨t, mem_closedBall_zero_iff.2 (abs_le.2 ht)⟩)), ?_⟩
    simp [h]

omit [TopologicalSpace S] in
/-- The cores of the annuli are the centre of their bicollar. -/
private theorem iUnion_core
    (h : ∀ i p, φ i p = c ((i, Circle.homeomorphSphere.symm p.1), p.2)) :
    ⋃ i, φ i '' {p | (p.2 : ℝ) = 0} = c '' (univ ×ˢ {0}) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(_, p.2), ⟨trivial, hp⟩, (h i p).symm⟩
  · rintro ⟨⟨⟨i, z⟩, t⟩, ⟨-, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, (Circle.homeomorphSphere z, ⟨0, by simp⟩), rfl, by simp [h]⟩

variable [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- Disjoint annuli in the interior of a surface are parts of disjoint open annuli. -/
private theorem exists_bicollar (o : Manifold.Orientation (𝓡∂ 2) S)
    (hφ : ∀ i, IsEmbedding (φ i)) (hint : ∀ i p, φ i p ∈ (𝓡∂ 2).interior S)
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) :
    ∃ c : (Fin n × Circle) × ℝ → S, IsOpenEmbedding c ∧
      ∀ i p, φ i p = c ((i, Circle.homeomorphSphere.symm p.1), p.2) := by
  let B : TopologicalSpace.Opens S :=
    ⟨(𝓡∂ 2).interior S, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩
  have hB : ∀ b : B, ∃ e : OpenPartialHomeomorph B ℂ, b ∈ e.source := fun b => by
    obtain ⟨e, he, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv) b.2 Filter.univ_mem
    refine ⟨e.subtypeRestr ⟨b⟩, ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact he
  let r : Circle × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1 := fun x =>
    (Circle.homeomorphSphere x.1, ⟨max (-1) (min 1 x.2), mem_closedBall_zero_iff.2 (abs_le.2
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)⟩)
  have hr : Continuous r := by fun_prop
  have hri : InjOn r (univ ×ˢ Icc (-1) 1) := fun x hx y hy h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [Subtype.mk.injEq, min_eq_right hx.2.2, min_eq_right hy.2.2, max_eq_right hx.2.1,
      max_eq_right hy.2.1] at h2
    exact Prod.ext (Circle.homeomorphSphere.injective h1) h2
  obtain ⟨c, hc, hcp⟩ := exists_isOpenEmbedding_annuli (o.restrictOpens B) (by simp) hB
    (p := fun i x => ⟨φ i (r x), hint i _⟩)
    (fun i => (((hφ i).continuous.comp hr).subtype_mk _).continuousOn)
    (fun i => fun x hx y hy h => hri hx hy ((hφ i).injective (congrArg Subtype.val h)))
    fun i j hij => by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
      exact disjoint_left.1 (hd hij) ⟨r x, rfl⟩ ⟨r y, congrArg Subtype.val h⟩
  refine ⟨fun x => c x, B.isOpenEmbedding'.comp hc, fun i p => ?_⟩
  have hp := abs_le.1 (mem_closedBall_zero_iff.1 p.2.2)
  have hrp : r (Circle.homeomorphSphere.symm p.1, p.2) = p := by
    simp [r, min_eq_right hp.2, max_eq_right hp.1]
  exact (congrArg (φ i) hrp).symm.trans (congrArg Subtype.val (hcp i _ _ hp)).symm

/-- **Annuli with the same cores are isotopic**, up to their order and parametrisations. -/
theorem exists_isotopy_annuli (o : Manifold.Orientation (𝓡∂ 2) S) {n' : ℕ}
    {φ' : Fin n' → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1 → S}
    (hφ : ∀ i, IsEmbedding (φ i)) (hint : ∀ i p, φ i p ∈ (𝓡∂ 2).interior S)
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hφ' : ∀ i, IsEmbedding (φ' i)) (hint' : ∀ i p, φ' i p ∈ (𝓡∂ 2).interior S)
    (hd' : Pairwise fun i j => Disjoint (range (φ' i)) (range (φ' j)))
    (hcore : ⋃ i, φ i '' {p | (p.2 : ℝ) = 0} = ⋃ i, φ' i '' {p | (p.2 : ℝ) = 0}) :
    ∃ (h : unitInterval → S ≃ₜ S) (e : Fin n ≃ Fin n')
      (f : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1),
      Continuous (fun p : unitInterval × S => h p.1 p.2) ∧ h 0 = .refl S ∧
        (∀ i p, h 1 (φ i p) = φ' (e i) (f i p)) ∧
        ∀ i p, ‖((f i p).2 : ℝ)‖ = 1 ↔ ‖(p.2 : ℝ)‖ = 1 := by
  obtain ⟨c, hc, hcφ⟩ := exists_bicollar o hφ hint hd
  obtain ⟨c', hc', hcφ'⟩ := exists_bicollar o hφ' hint' hd'
  obtain ⟨h, hh, h0, -, h1⟩ := isotopicWithCompactSupport_closedBand hc hc'
    (by rw [← iUnion_core hcφ, ← iUnion_core hcφ', hcore])
  have hemb : ∀ {m : ℕ} {φ : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      closedBall (0 : ℝ) 1 → S}, (∀ i, IsEmbedding (φ i)) →
      (Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) →
      IsEmbedding fun a : Fin m × _ => φ a.1 a.2 := fun {m φ} hφ hd => by
    refine ((continuous_prod_of_discrete_left.2 fun i =>
      (hφ i).continuous).isClosedEmbedding ?_).isEmbedding
    rintro ⟨i, p⟩ ⟨j, q⟩ (hpq : φ i p = φ j q)
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_iff_forall_ne.1 (hd hij) ⟨p, rfl⟩ ⟨q, rfl⟩ hpq
    rw [(hφ i).injective hpq]
  let k := ((h 1).image (range fun a : Fin n × _ => φ a.1 a.2)).trans (Homeomorph.setCongr
    (t := range fun a : Fin n' × _ => φ' a.1 a.2)
    (by rw [range_eq_band hcφ, h1, range_eq_band hcφ']))
  let g := (hemb hφ hd).toHomeomorph.trans (k.trans (hemb hφ' hd').toHomeomorph.symm)
  have hg : ∀ a, h 1 (φ a.1 a.2) = φ' (g a).1 (g a).2 := fun a =>
    (congrArg Subtype.val ((hemb hφ' hd').toHomeomorph.apply_symm_apply
      (k ((hemb hφ hd).toHomeomorph a)))).symm
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace (closedBall (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
  obtain ⟨e, f, hef⟩ := exists_components g
  refine ⟨h, e, f, hh, h0, fun i p => by rw [hg (i, p), hef], fun i p => ?_⟩
  have hle : ∀ s : closedBall (0 : ℝ) 1, ‖(s : ℝ)‖ = 1 ↔ ¬ ‖(s : ℝ)‖ < 1 := fun s =>
    ⟨fun hs => hs.not_lt, fun hs => (mem_closedBall_zero_iff.1 s.2).antisymm (not_lt.1 hs)⟩
  rw [hle, hle, ← mem_interior_range_iff hc hcφ i p,
    ← mem_interior_range_iff hc' hcφ' (e i) (f i p), ← h1, ← (h 1).image_interior,
    show φ' (e i) (f i p) = h 1 (φ i p) by rw [hg (i, p), hef], (h 1).injective.mem_set_image]

end Surface
