import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Topology.CircleFundamentalGroup
import Mathlib.GroupTheory.OrderOfElement

/-!
# Integral cocycles on triangles with torsion fundamental group

An integral cocycle on the edges of realised triangles is the increase, along the edges, of a map
to the circle, affine on each triangle. When the loops have finite order that map has a real lift,
so the cocycle is a coboundary.
-/

open Set Topology Geometry
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- A finite union of closed simplices is locally path connected. -/
theorem locallyPathConnectedSpace_biUnion_convexHull (T : Finset (Finset E)) :
    LocallyPathConnectedSpace ↥(⋃ t ∈ T, convexHull ℝ (t : Set E)) := by
  set A := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  let π : (Σ t : T, ↥(convexHull ℝ (t.1 : Set E))) → A :=
    fun q ↦ ⟨q.2, mem_iUnion₂.2 ⟨q.1.1, q.1.2, q.2.2⟩⟩
  have : ∀ t : T, LocallyPathConnectedSpace ↥(convexHull ℝ (t.1 : Set E)) :=
    fun t ↦ (convex_convexHull ℝ _).locallyPathConnectedSpace
  have : ∀ t : T, CompactSpace ↥(convexHull ℝ (t.1 : Set E)) :=
    fun t ↦ isCompact_iff_compactSpace.1 (t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hc : Continuous π := continuous_sigma fun t ↦ continuous_subtype_val.subtype_mk _
  refine (hc.isClosedMap.isQuotientMap hc fun y ↦ ?_).locallyPathConnectedSpace
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
  exact ⟨⟨⟨t, ht⟩, ⟨y.1, hyt⟩⟩, rfl⟩

/-- On connected realised triangles whose loops have finite order, an integral cocycle on the
edges is a coboundary. -/
theorem exists_potential_of_isOfFinOrder [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {T : Finset (Finset E)} (hTK : ∀ t ∈ T, t ∈ K.faces)
    (h3 : ∀ t ∈ T, t.card = 3)
    (hconn : _root_.IsConnected (⋃ t ∈ T, convexHull ℝ (t : Set E)))
    (htor : ∀ (y : ↥(⋃ t ∈ T, convexHull ℝ (t : Set E))) (g : FundamentalGroup _ y),
      IsOfFinOrder g)
    {z : E → E → ℤ} (hanti : ∀ a b, z b a = -z a b)
    (hz : ∀ a b c, ({a, b, c} : Finset E) ∈ T → z a b + z b c + z c a = 0) :
    ∃ φ : E → ℤ, ∀ a b, ({a, b} : Finset E) ∈ edges T → z a b = φ b - φ a := by
  classical
  set A := ⋃ t ∈ T, convexHull ℝ (t : Set E) with hA
  have := locallyPathConnectedSpace_biUnion_convexHull T
  have : ConnectedSpace A := Subtype.connectedSpace hconn
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hdiag : ∀ a, z a a = 0 := fun a ↦ by linarith [hanti a a]
  -- any three vertices of a triangle close up
  have hthree : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, z a b + z b c + z c a = 0 := by
    intro t ht a ha b hb c hc
    rcases eq_or_ne a b with rfl | hab
    · rw [hdiag, hanti a c]; ring
    rcases eq_or_ne b c with rfl | hbc
    · rw [hdiag, hanti a b]; ring
    rcases eq_or_ne a c with rfl | hac
    · rw [hdiag, hanti a b]; ring
    refine hz a b c ?_
    rwa [Finset.eq_of_subset_of_card_le (s := {a, b, c}) (t := t)
      (by simp [Finset.insert_subset_iff, ha, hb, hc])
      (by rw [h3 t ht, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩])]
  have hne : ∀ t : T, t.1.Nonempty := fun t ↦ K.nonempty_of_mem_faces (hTK t.1 t.2)
  choose base hbase using hne
  let G : T → E → Circle := fun t y ↦
    Circle.exp (2 * Real.pi * vertexMap K (fun v ↦ (z (base t) v : ℝ)) y)
  have hGc : ∀ t, ContinuousOn (G t) (convexHull ℝ (t.1 : Set E)) := fun t ↦
    Circle.exp.continuous.comp_continuousOn
      (((isPiecewiseAffineOn_vertexMap hK _).1.mono
        (K.convexHull_subset_space (hTK t.1 t.2))).const_smul (2 * Real.pi))
  have hagree : ∀ t t' : T,
      EqOn (G t) (G t') (convexHull ℝ (t.1 : Set E) ∩ convexHull ℝ (t'.1 : Set E)) := by
    intro t t' y hy
    have hu := K.inter_subset_convexHull (hTK _ t.2) (hTK _ t'.2) hy
    rw [← Finset.coe_inter] at hu
    obtain ⟨v, hv⟩ := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hu⟩)
    have huK := K.down_closed (hTK _ t.2) Finset.inter_subset_left ⟨v, hv⟩
    obtain ⟨-, -, hsum, -⟩ := bary_spec huK hu
    obtain ⟨hvt, hvt'⟩ := Finset.mem_inter.1 hv
    have key : vertexMap K (fun w ↦ (z (base t) w : ℝ)) y =
        vertexMap K (fun w ↦ (z (base t') w : ℝ)) y +
          ((z (base t) v - z (base t') v : ℤ) : ℝ) := by
      rw [vertexMap_eq_sum huK hu, vertexMap_eq_sum huK hu,
        ← one_mul ((_ : ℤ) : ℝ), ← hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      obtain ⟨hwt, hwt'⟩ := Finset.mem_inter.1 hw
      have h1 := hthree _ t.2 _ (hbase t) v hvt w hwt
      have h2 := hthree _ t'.2 _ (hbase t') v hvt' w hwt'
      rw [hanti (base t) w] at h1
      rw [hanti (base t') w] at h2
      simp only [smul_eq_mul, ← mul_add]
      congr 1
      have : z (base t) w = z (base t') w + (z (base t) v - z (base t') v) := by linarith
      exact_mod_cast this
    show Circle.exp _ = Circle.exp _
    rw [key, mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (((_ : ℤ) : ℝ)),
      Circle.exp_int_mul_two_pi, mul_one]
  have hmem : ∀ y : A, ∃ t : T, y.1 ∈ convexHull ℝ (t.1 : Set E) := fun y ↦ by
    obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 y.2
    exact ⟨⟨t, ht⟩, hy⟩
  choose sel hsel using hmem
  let f : A → Circle := fun y ↦ G (sel y) y
  have hf : ∀ (t : T) (y : A), y.1 ∈ convexHull ℝ (t.1 : Set E) → f y = G t y := fun t y hy ↦
    hagree _ _ ⟨hsel y, hy⟩
  have hfc : Continuous f := by
    rw [← continuousOn_univ]
    refine ((locallyFinite_of_finite fun t : T ↦ (Subtype.val : A → E) ⁻¹'
      convexHull ℝ (t.1 : Set E)).continuousOn_iUnion
        (fun t ↦ (t.1.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val)
        fun t ↦ ?_).mono fun y _ ↦ mem_iUnion.2 ⟨sel y, hsel y⟩
    exact ((hGc t).comp continuous_subtype_val.continuousOn fun y hy ↦ hy).congr
      fun y hy ↦ hf t y hy
  -- at the vertices the map is one
  have hvert : ∀ (t : T) (v : E), v ∈ t.1 → ∀ hv : v ∈ A, f ⟨v, hv⟩ = 1 := by
    intro t v hvt hv
    have hvh := subset_convexHull ℝ _ (Finset.mem_coe.2 hvt)
    rw [hf t ⟨v, hv⟩ hvh]
    show Circle.exp _ = 1
    rw [vertexMap_vertex (hTK _ t.2) hvt, mul_comm, Circle.exp_int_mul_two_pi]
  have hvA : ∀ (t : T) (v : E), v ∈ t.1 → v ∈ A := fun t v hv ↦
    mem_iUnion₂.2 ⟨t.1, t.2, subset_convexHull ℝ _ hv⟩
  obtain ⟨y₁, hy₁⟩ := hconn.nonempty
  let a₀ : A := ⟨base (sel ⟨y₁, hy₁⟩), hvA _ _ (hbase _)⟩
  have ha₀ : f a₀ = 1 := hvert _ _ (hbase _) _
  -- loops of finite order do not turn
  have hle : (FundamentalGroup.map ⟨f, hfc⟩ a₀).range ≤
      (FundamentalGroup.mapOfEq ⟨Circle.exp, Circle.exp.continuous⟩
        (show Circle.exp 0 = f a₀ by rw [Circle.exp_zero, ha₀])).range := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int
    have key : ∀ (b : Circle) (e : FundamentalGroup Circle b ≃* Multiplicative ℤ)
        (x : FundamentalGroup Circle b), IsOfFinOrder x → x = 1 := fun b e x hx ↦
      e.injective ((e.toMonoidHom.isOfFinOrder hx).eq_one'.trans (map_one e).symm)
    rw [key (f a₀) (by rw [ha₀]; exact e) _
      ((FundamentalGroup.map ⟨f, hfc⟩ a₀).isOfFinOrder (htor a₀ g))]
    exact one_mem _
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f := ⟨f, hfc⟩) _ hle
  have hθ' : ∀ y : A, Circle.exp (θ y) = f y := fun y ↦ congrFun hθ y
  have hint : ∀ v, ∃ m : ℤ, ∀ hv : v ∈ A, f ⟨v, hv⟩ = 1 → θ ⟨v, hv⟩ = m * (2 * Real.pi) := by
    intro v
    by_cases h : ∃ hv : v ∈ A, f ⟨v, hv⟩ = 1
    · obtain ⟨hv, h1⟩ := h
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((hθ' ⟨v, hv⟩).trans h1)
      exact ⟨m, fun _ _ ↦ hm⟩
    · exact ⟨0, fun hv h1 ↦ absurd ⟨hv, h1⟩ h⟩
  choose φ hφ using hint
  refine ⟨φ, fun a b hab ↦ ?_⟩
  obtain ⟨-, t, ht, habt⟩ := mem_edges.1 hab
  have hat : a ∈ t := habt (by simp)
  have hbt : b ∈ t := habt (by simp)
  let t' : T := ⟨t, ht⟩
  have hseg : ∀ s : unitInterval, AffineMap.lineMap a b (s : ℝ) ∈ convexHull ℝ (t : Set E) :=
    fun s ↦ (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hat)
      (subset_convexHull ℝ _ hbt) s.2
  let γ : unitInterval → A := fun s ↦
    ⟨AffineMap.lineMap a b (s : ℝ), mem_iUnion₂.2 ⟨t, ht, hseg s⟩⟩
  have hγ : Continuous γ :=
    ((AffineMap.lineMap_continuous).comp continuous_subtype_val).subtype_mk _
  obtain ⟨gA, hgA⟩ := exists_affine_interpolation (K.indep (hTK t ht))
    (fun v ↦ (z (base t') v : ℝ))
  have hval : ∀ s : unitInterval, f (γ s) =
      Circle.exp (2 * Real.pi * ((z (base t') a : ℝ) + (s : ℝ) * z a b)) := by
    intro s
    rw [hf t' (γ s) (hseg s)]
    show Circle.exp _ = _
    congr 2
    rw [vertexMap_eq_affine (hTK t ht) (hseg s) hgA, ← ContinuousAffineMap.coe_toAffineMap,
      AffineMap.apply_lineMap, ContinuousAffineMap.coe_toAffineMap, hgA a hat, hgA b hbt,
      AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    have h := hthree t ht _ (hbase t') a hat b hbt
    rw [hanti (base t') b] at h
    have : z (base t') b = z (base t') a + z a b := by linarith
    rw [this]
    push_cast
    ring
  -- the difference from the affine lift is constant
  let D : unitInterval → ℝ := fun s ↦
    θ (γ s) - 2 * Real.pi * ((z (base t') a : ℝ) + (s : ℝ) * z a b)
  have hDc : Continuous D := (θ.continuous.comp hγ).sub (by fun_prop)
  have hDexp : ∀ s, Circle.exp (D s) = 1 := fun s ↦ by
    rw [Circle.exp_sub, hθ', hval, div_self']
  have : DiscreteTopology (Circle.exp ⁻¹' {1}) := (Circle.isCoveringMap_exp 1).1
  have hDs : Continuous fun s ↦ (⟨D s, hDexp s⟩ : Circle.exp ⁻¹' {1}) := hDc.subtype_mk hDexp
  have hD : D 0 = D 1 := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hDs)
  have h0 : (γ 0).1 = a := by simp [γ]
  have h1 : (γ 1).1 = b := by simp [γ]
  have hθa : θ (γ 0) = φ a * (2 * Real.pi) := by
    have : γ 0 = ⟨a, hvA t' a hat⟩ := Subtype.ext h0
    rw [this]; exact hφ a _ (hvert t' a hat _)
  have hθb : θ (γ 1) = φ b * (2 * Real.pi) := by
    have : γ 1 = ⟨b, hvA t' b hbt⟩ := Subtype.ext h1
    rw [this]; exact hφ b _ (hvert t' b hbt _)
  simp only [D, hθa, hθb, Icc.coe_zero, Icc.coe_one, zero_mul, add_zero, one_mul] at hD
  have : (z a b : ℝ) = φ b - φ a := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)
    (by linarith)
  exact_mod_cast this

end Canon
