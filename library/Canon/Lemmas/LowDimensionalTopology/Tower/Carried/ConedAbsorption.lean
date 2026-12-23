/-
The coned space below the apexes carried onto the manifold along a collar.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedWeights
import Canon.Lemmas.LowDimensionalTopology.Tower.CollarAbsorption
import Canon.Lemmas.LowDimensionalTopology.Tower.PrismMap
import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Lemmas.Port.Manifold.InvarianceOfDomain
import Canon.Lemmas.Port.Manifold.PL.TopologicalChart

/-!
# The truncated coned space inside the manifold

Let a complex in space have a three-manifold as its space, with a collar of the frontier.  The
coned space cut off at a weight at the apexes is the complex of the manifold with an external
collar over the boundary triangles, so it is carried onto the manifold by a bijection with few
pieces in each tetrahedron.  The cut becomes the frontier, and inside the manifold the map is
homotopic to the collapse.

* `LowDimensionalTopology.Tower.frontier_space_eq`: the frontier is the union of the boundary triangles.
* `LowDimensionalTopology.Tower.exists_conedAbsorption`: **the bijection**.
-/

open Set Port.TriangleSurface
open Port (IsPLManifoldSet topFaces mem_topFaces)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

include hX in
/-- **The frontier is the union of the boundary triangles.** -/
theorem frontier_space_eq :
    frontier K.space = ⋃ u ∈ boundaryTriangles (topFaces hK 3),
      convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hclosed : IsClosed K.space :=
    hK.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have hiff : ∀ x : K.space, (x : EuclideanSpace ℝ (Fin 3)) ∈ interior K.space ↔
      x ∈ Port.manifoldInterior 3 K.space := by
    refine fun x => ⟨Port.mem_manifoldInterior_subtype, fun ⟨e, he⟩ => ?_⟩
    have hopen := Port.isOpen_image_of_continuousOn_injOn e.open_target
      (f := fun v => (e.symm v : EuclideanSpace ℝ (Fin 3)))
      (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
      fun a ha b hb h => e.symm.injOn ha hb (Subtype.ext h)
    refine interior_maximal ?_ hopen ⟨e x, e.map_source he, ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      exact (e.symm v).2
    · show ((e.symm (e x) : K.space) : EuclideanSpace ℝ (Fin 3)) = x
      rw [e.left_inv he]
  ext x
  rw [hclosed.frontier_eq, mem_iUnion₂]
  constructor
  · rintro ⟨hx, hint⟩
    obtain ⟨s, hs, hxs⟩ := Port.exists_face_mem_openFace K hx
    obtain ⟨u, hu, hsu⟩ := Port.exists_boundaryTriangle_superset hK hX hs hxs
      ((Port.mem_plBoundary_iff_mem_manifoldBoundary hX ⟨x, hx⟩).2 fun h =>
        hint ((hiff ⟨x, hx⟩).2 h))
    exact ⟨u, hu, convexHull_mono (Finset.coe_subset.2 hsu) (Port.openFace_subset_convexHull s hxs)⟩
  · rintro ⟨u, hu, hxu⟩
    have hb := Port.convexHull_subset_plBoundary hK hX hu hxu
    exact ⟨hb.1, fun hint => (Port.mem_plBoundary_iff_mem_manifoldBoundary hX ⟨x, hb.1⟩).1 hb
      ((hiff ⟨x, hb.1⟩).1 hint)⟩

/-- The point with given weights at the numbered vertices. -/
def namedPoint :
    (Fin ((complexVertices hK).card + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ j, (LinearMap.proj j).smulRight (vertexPosition hK j)

/-- Sums over the numbers are sums over the vertices and the apexes. -/
theorem sum_vertexNumber {M : Type*} [AddCommGroup M]
    (f : Fin ((complexVertices hK).card + 1) → M) :
    ∑ j, f j = (∑ a ∈ complexVertices hK, f (vertexNumber hK (some a))) + f (Fin.last _) := by
  rw [Fin.sum_univ_castSucc, ← Finset.sum_coe_sort (complexVertices hK),
    ← Equiv.sum_comp (complexVertices hK).equivFin fun j => f (Fin.castSucc j)]
  simp [vertexNumber]

/-- The point is the combination of the vertices. -/
theorem namedPoint_eq {y : Fin ((complexVertices hK).card + 1) → ℝ} :
    namedPoint hK y = ∑ a ∈ complexVertices hK, y (vertexNumber hK (some a)) • a := by
  simp only [namedPoint, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rw [sum_vertexNumber hK]
  rw [show vertexPosition hK (Fin.last _) = 0 by simp [vertexPosition], smul_zero, add_zero]
  exact Finset.sum_congr rfl fun a ha => by rw [vertexPosition_vertexNumber hK ha]

/-- Weights without apex in a member give a point over its real vertices, with these weights as
coordinates. -/
theorem namedPoint_spec (hX : IsPLManifoldSet 3 K.space)
    {m : Finset (Option (EuclideanSpace ℝ (Fin 3)))} (hm : m ∈ conedTets hK)
    {y : Fin ((complexVertices hK).card + 1) → ℝ} (hnn : ∀ j, 0 ≤ y j) (hsum : ∑ j, y j = 1)
    (h0 : y (Fin.last _) = 0) (hsupp : ∀ j ∉ m.image (vertexNumber hK), y j = 0) :
    namedPoint hK y ∈ convexHull ℝ (Finset.eraseNone m : Set (EuclideanSpace ℝ (Fin 3))) ∧
      Finset.eraseNone m ∈ K.faces ∧
      ∀ a ∈ complexVertices hK,
        Port.bary K a (namedPoint hK y) = y (vertexNumber hK (some a)) := by
  classical
  have hfam := isClosedFamily_conedTets hK hX
  set s := Finset.eraseNone m
  have hsV : s ⊆ complexVertices hK := fun a ha =>
    mem_complexVertices hK hm (Finset.mem_eraseNone.1 ha)
  have hout : ∀ a ∈ complexVertices hK, a ∉ s → y (vertexNumber hK (some a)) = 0 := by
    intro a ha has
    refine hsupp _ fun hj => ?_
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 hj
    obtain ⟨q, hq, haq⟩ := Finset.mem_biUnion.1 ha
    obtain rfl := vertexNumber_inj hK hm (mem_coneFamily.2 (.inl ⟨q, hq, rfl⟩)) hv
      (Finset.mem_map_of_mem _ haq) e
    exact has (Finset.mem_eraseNone.2 hv)
  have hs1 : ∑ a ∈ s, y (vertexNumber hK (some a)) = 1 := by
    rw [Finset.sum_subset hsV hout, ← hsum, sum_vertexNumber hK y, h0, add_zero]
  have hP : namedPoint hK y = ∑ a ∈ s, y (vertexNumber hK (some a)) • a := by
    rw [namedPoint_eq, Finset.sum_subset hsV fun a ha has => by rw [hout a ha has, zero_smul]]
  have hsK : s ∈ K.faces := by
    obtain ⟨q, hq, hsub⟩ := exists_superset_eraseNone hm
    exact K.down_closed ((mem_topFaces hK).1 hq).1 hsub
      (Finset.nonempty_of_sum_ne_zero (hs1 ▸ one_ne_zero))
  refine ⟨hP ▸ Finset.mem_convexHull'.2 ⟨_, fun a _ => hnn _, hs1, rfl⟩, hsK, fun a ha => ?_⟩
  rw [hP, Port.bary_eq hsK (fun a _ => hnn _) hs1]
  split_ifs with has
  · rfl
  · exact (hout a ha has).symm

/-- Weights without apex in the complex of names are those of a member. -/
theorem exists_member_of_mem_stdRealization {y : Fin ((complexVertices hK).card + 1) → ℝ}
    (hy : y ∈ (nameComplex hK).stdRealization) (h0 : y (Fin.last _) = 0) :
    ∃ m ∈ conedTets hK, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
      ∀ j ∉ m.image (vertexNumber hK), y j = 0 := by
  classical
  obtain ⟨F, hF, hnn, hsum, hz⟩ := mem_stdRealization_iff.1 hy
  rcases hF.2 with ⟨m, hm, hsub⟩ | ⟨v, rfl⟩
  · exact ⟨m, hm, hnn, hsum, fun j hj => hz j fun h => hj (hsub h)⟩
  induction v using Fin.lastCases with
  | last =>
    have h1 : y (Fin.last _) = 1 :=
      (Finset.sum_eq_single _ (fun j _ hj => hz j (by simpa using hj)) (by simp)).symm.trans hsum
    linarith
  | cast i =>
    obtain ⟨q, hq, haq⟩ := Finset.mem_biUnion.1 ((complexVertices hK).equivFin.symm i).2
    refine ⟨q.map Function.Embedding.some, mem_coneFamily.2 (.inl ⟨q, hq, rfl⟩), hnn, hsum,
      fun j hj => hz j fun hj' => hj (Finset.mem_image.2
        ⟨some ((complexVertices hK).equivFin.symm i).1, Finset.mem_map_of_mem _ haq, ?_⟩)⟩
    rw [Finset.mem_singleton.1 hj']
    simp [vertexNumber]

include hX in
/-- **The positions carry the complex of names with its collar onto that of the manifold.** -/
theorem bijOn_namedPoint :
    BijOn ((namedPoint hK).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      (collared {y | y ∈ (nameComplex hK).stdRealization ∧
          ∀ a ∈ ({Fin.last _} : Finset (Fin ((complexVertices hK).card + 1))), y a = 0}
        {y | y ∈ (nameComplex hK).stdRealization ∧
          (∀ a ∈ ({Fin.last _} : Finset (Fin ((complexVertices hK).card + 1))), y a = 0) ∧
            ∃ F ∈ (nameComplex hK).faces,
              (∃ a ∈ ({Fin.last _} : Finset (Fin ((complexVertices hK).card + 1))), a ∈ F) ∧
                ∀ i ∉ F, y i = 0} fun _ => 1)
      (collared K.space (frontier K.space) fun _ => 1) := by
  classical
  have hlast : ∀ {y : Fin ((complexVertices hK).card + 1) → ℝ},
      (∀ a ∈ ({Fin.last _} : Finset (Fin ((complexVertices hK).card + 1))), y a = 0) →
        y (Fin.last _) = 0 := fun h => h _ (Finset.mem_singleton_self _)
  have hbary : ∀ {y}, y ∈ (nameComplex hK).stdRealization → y (Fin.last _) = 0 →
      namedPoint hK y ∈ K.space ∧
        ∀ a ∈ complexVertices hK,
          Port.bary K a (namedPoint hK y) = y (vertexNumber hK (some a)) := by
    intro y hy h0
    obtain ⟨m, hm, hnn, hsum, hsupp⟩ := exists_member_of_mem_stdRealization hK hy h0
    obtain ⟨h1, h2, h3⟩ := namedPoint_spec hK hX hm hnn hsum h0 hsupp
    exact ⟨K.convexHull_subset_space h2 h1, h3⟩
  have hfront : ∀ {y}, y ∈ (nameComplex hK).stdRealization → y (Fin.last _) = 0 →
      (∃ F ∈ (nameComplex hK).faces,
        (∃ a ∈ ({Fin.last _} : Finset (Fin ((complexVertices hK).card + 1))), a ∈ F) ∧
          ∀ i ∉ F, y i = 0) → namedPoint hK y ∈ frontier K.space := by
    rintro y hy h0 ⟨F, hF, ⟨a, ha, haF⟩, hzF⟩
    obtain ⟨-, -, hnn, hsum, -⟩ := mem_stdRealization_iff.1 hy
    obtain rfl := Finset.mem_singleton.1 ha
    obtain ⟨m, hm, hsub⟩ : ∃ m ∈ conedTets hK, F ⊆ m.image (vertexNumber hK) := by
      rcases hF.2 with h | ⟨v, rfl⟩
      · exact h
      · obtain rfl := Finset.mem_singleton.1 haF
        have h1 : y (Fin.last _) = 1 :=
          (Finset.sum_eq_single _ (fun j _ hj => hzF j (by simpa using hj)) (by simp)).symm.trans
            hsum
        linarith
    obtain ⟨hhull, -, -⟩ := namedPoint_spec hK hX hm hnn hsum h0
      fun j hj => hzF j fun h => hj (hsub h)
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 (hsub haF)
    obtain rfl : v = none := by
      cases v with
      | none => rfl
      | some a =>
        rw [vertexNumber, Option.elim, dif_pos (mem_complexVertices hK hm hv)] at e
        exact absurd e (Fin.castSucc_lt_last _).ne
    obtain ⟨G, hG, rfl⟩ := exists_eq_insertNone hm hv
    rw [Finset.eraseNone_insertNone] at hhull
    rw [frontier_space_eq hK hX]
    exact mem_iUnion₂.2 ⟨G, hG, hhull⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, u⟩ (⟨⟨hy, h0⟩, hu⟩ | ⟨⟨hy, h0, hF⟩, hu⟩)
    · exact Or.inl ⟨(hbary hy (hlast h0)).1, hu⟩
    · exact Or.inr ⟨hfront hy (hlast h0) hF, hu⟩
  · rintro ⟨y, u⟩ hy ⟨y', u'⟩ hy' he
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk.injEq] at he
    obtain ⟨h, rfl⟩ := he
    obtain ⟨h1, h2⟩ : y ∈ (nameComplex hK).stdRealization ∧ y (Fin.last _) = 0 :=
      hy.elim (fun h => ⟨h.1.1, hlast h.1.2⟩) fun h => ⟨h.1.1, hlast h.1.2.1⟩
    obtain ⟨h1', h2'⟩ : y' ∈ (nameComplex hK).stdRealization ∧ y' (Fin.last _) = 0 :=
      hy'.elim (fun h => ⟨h.1.1, hlast h.1.2⟩) fun h => ⟨h.1.1, hlast h.1.2.1⟩
    refine Prod.ext (funext fun j => ?_) rfl
    induction j using Fin.lastCases with
    | last => exact h2.trans h2'.symm
    | cast i =>
      have ha := ((complexVertices hK).equivFin.symm i).2
      have e : vertexNumber hK (some ((complexVertices hK).equivFin.symm i).1) = i.castSucc := by
        simp [vertexNumber]
      have := (hbary h1 h2).2 _ ha
      rw [h, (hbary h1' h2').2 _ ha, e] at this
      exact this.symm
  · rintro ⟨x, u⟩ hxu
    have hxs : x ∈ K.space := hxu.elim (fun h => h.1) fun h =>
      (hK.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ).frontier_subset h.1
    -- the weights of a point
    set y : Fin ((complexVertices hK).card + 1) → ℝ :=
      Fin.lastCases 0 fun i => Port.bary K ((complexVertices hK).equivFin.symm i).1 x with hy
    have hyv : ∀ a ∈ complexVertices hK, y (vertexNumber hK (some a)) = Port.bary K a x :=
      fun a ha => by simp [hy, vertexNumber, ha]
    have h0 : y (Fin.last _) = 0 := by simp [hy]
    have key : ∀ {s : Finset (EuclideanSpace ℝ (Fin 3))}
        {m : Finset (Option (EuclideanSpace ℝ (Fin 3)))}, s ∈ K.faces → m ∈ conedTets hK →
          s ⊆ Finset.eraseNone m → x ∈ convexHull ℝ (s : Set _) →
        (∀ j ∉ m.image (vertexNumber hK), y j = 0) ∧
          y ∈ (nameComplex hK).stdRealization ∧ namedPoint hK y = x := by
      intro s m hs hm hsm hxs
      obtain ⟨hnn, hzero, hsum, hx⟩ := Port.bary_spec hs hxs
      have hsV : s ⊆ complexVertices hK := fun a ha =>
        mem_complexVertices hK hm (Finset.mem_eraseNone.1 (hsm ha))
      have hz : ∀ j ∉ m.image (vertexNumber hK), y j = 0 := fun j hj => by
        induction j using Fin.lastCases with
        | last => exact h0
        | cast i =>
          simp only [hy, Fin.lastCases_castSucc]
          refine hzero _ fun hi => hj (Finset.mem_image.2
            ⟨some ((complexVertices hK).equivFin.symm i).1, Finset.mem_eraseNone.1 (hsm hi), ?_⟩)
          simp [vertexNumber]
      have hsum' : ∑ j, y j = 1 := by
        rw [sum_vertexNumber hK, h0, add_zero, Finset.sum_congr rfl hyv,
          ← Finset.sum_subset hsV fun a _ ha => hzero a ha, hsum]
      refine ⟨hz, mem_stdRealization_iff.2 ⟨m.image (vertexNumber hK),
        ⟨Finset.Nonempty.image ?_ _, .inl ⟨m, hm, subset_rfl⟩⟩, fun j => ?_, hsum', hz⟩, ?_⟩
      · exact (K.nonempty_of_mem_faces hs).imp' some fun a ha => Finset.mem_eraseNone.1 (hsm ha)
      · induction j using Fin.lastCases with
        | last => exact h0.ge
        | cast i => simpa [hy] using hnn _
      · rw [namedPoint_eq, Finset.sum_congr rfl fun a ha => by rw [hyv a ha],
          ← Finset.sum_subset hsV fun a _ ha => by rw [hzero a ha, zero_smul], hx]
    rcases hxu with ⟨hx, hu⟩ | ⟨hx, hu⟩
    · obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨q, hq, hsq⟩ := Port.exists_topFace_superset hK hX hs
      obtain ⟨-, hmem, hPx⟩ := key hs (mem_coneFamily.2 (.inl ⟨q, hq, rfl⟩))
        (fun a ha => by simpa using hsq ha) hxs
      exact ⟨(y, u), Or.inl ⟨⟨hmem, fun a ha => by rw [Finset.mem_singleton.1 ha]; exact h0⟩, hu⟩,
        Prod.ext hPx rfl⟩
    · rw [frontier_space_eq hK hX, mem_iUnion₂] at hx
      obtain ⟨G, hG, hxG⟩ := hx
      have hm : Finset.insertNone G ∈ conedTets hK := mem_coneFamily.2 (.inr ⟨G, hG, rfl⟩)
      obtain ⟨hz, hmem, hPx⟩ := key ((Port.mem_boundaryTriangles_topFaces hK).1 hG).1 hm
        (by rw [Finset.eraseNone_insertNone]) hxG
      refine ⟨(y, u), Or.inr ⟨⟨hmem, fun a ha => by rw [Finset.mem_singleton.1 ha]; exact h0, _,
        ⟨Finset.Nonempty.image ⟨none, Finset.none_mem_insertNone⟩ _, .inl ⟨_, hm, subset_rfl⟩⟩,
          ⟨_, Finset.mem_singleton_self _,
            Finset.mem_image.2 ⟨none, Finset.none_mem_insertNone, vertexNumber_none hK⟩⟩, hz⟩, hu⟩,
        Prod.ext hPx rfl⟩

/-- **The truncated coned space carried onto the manifold.**  The cut goes to the frontier, each
tetrahedron has few pieces, and inside the manifold the map is homotopic to the collapse. -/
theorem exists_conedAbsorption {P L : ℕ} {b : ℝ}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hc : ContinuousOn c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hcX : MapsTo c (frontier K.space ×ˢ Icc (0 : ℝ) 1) K.space)
    (hinv : LeftInvOn ci c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hc0 : ∀ x ∈ frontier K.space, c (x, 0) = x)
    (htop : frontier (K.space \ c '' (frontier K.space ×ˢ Ico (0 : ℝ) 1)) =
      c '' (frontier K.space ×ˢ {1}))
    (hP : HasPiecesOn P c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hL : HasPiecesOn L ci (c '' (frontier K.space ×ˢ Icc (0 : ℝ) 1)))
    (hb : 0 < b) (hb1 : b < 1) :
    ∃ Θ : (conedGluing hK hX).space → EuclideanSpace ℝ (Fin 3),
      ContinuousOn Θ {z | apexWeight hK hX z ≤ b} ∧
      BijOn Θ {z | apexWeight hK hX z ≤ b} K.space ∧
      (∀ z, apexWeight hK hX z ≤ b → (Θ z ∈ frontier K.space ↔ apexWeight hK hX z = b)) ∧
      (∀ t, ∃ g : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3),
        HasPiecesOn ((P * L + 1 + P) * ((complexVertices hK).card + 2)) g (Subtype.val ''
          {y | apexWeight hK hX (Quot.mk _ ⟨t, y⟩) ≤ b}) ∧
        ContinuousOn g (Subtype.val '' {y | apexWeight hK hX (Quot.mk _ ⟨t, y⟩) ≤ b}) ∧
        ∀ y : stdSimplex ℝ (Fin 4), apexWeight hK hX (Quot.mk _ ⟨t, y⟩) ≤ b →
          Θ (Quot.mk _ ⟨t, y⟩) = g y) ∧
      ∃ H : ℝ × (conedGluing hK hX).space → EuclideanSpace ℝ (Fin 3),
        ContinuousOn H (Icc 0 1 ×ˢ {z | apexWeight hK hX z ≤ b}) ∧
        MapsTo H (Icc 0 1 ×ˢ {z | apexWeight hK hX z ≤ b}) K.space ∧
        ∀ z, apexWeight hK hX z ≤ b → H (0, z) = Θ z ∧ H (1, z) = collapsePoint hK hX z := by
  classical
  have hcpt : IsCompact K.space :=
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨Γ, hΓc, hΓp, hΓb, -, hΓf, H, hHc, hHX, hH⟩ :=
    exists_collarAbsorption hcpt hc hcX hinv hc0 htop hP hL
  set A : Finset (Fin ((complexVertices hK).card + 1)) := {Fin.last _} with hA
  have hA1 : ∀ s ∈ (nameComplex hK).faces, (s ∩ A).card ≤ 1 := fun s _ =>
    (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_singleton _).le
  obtain ⟨hpc, hpp, hpb, -⟩ := exists_prismMap hA1 (fun F _ F' _ a ha a' ha' _ _ _ _ _ _ =>
    (Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 ha').symm) hb hb1
  set Φ := (namedPoint hK).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hW := bijOn_vertexWeights hK hX hb1
  have hQ := bijOn_namedPoint hK hX
  set F : (conedGluing hK hX).space → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun z => Φ (prismMap A b (vertexWeights hK hX z))
  have hFb : BijOn F {z | apexWeight hK hX z ≤ b}
      (collared K.space (frontier K.space) fun _ => 1) :=
    hQ.comp (hpb.comp hW)
  have hFc : ContinuousOn F {z | apexWeight hK hX z ≤ b} :=
    hΦ.comp_continuousOn (hpc.comp (continuous_vertexWeights hK hX).continuousOn hW.mapsTo)
  have hmarked : ∀ z, ∑ a ∈ A, vertexWeights hK hX z a = apexWeight hK hX z := fun z => by
    rw [hA, Finset.sum_singleton, vertexWeights_last]
  refine ⟨Γ ∘ F, hΓc.comp hFc hFb.mapsTo, hΓb.comp hFb, fun z hz => ?_, fun t => ?_, ?_⟩
  · rw [Function.comp_apply, hΓf _ (hFb.mapsTo hz)]
    simp only [F, Φ, LinearMap.prodMap_apply, prismMap, LinearMap.id_apply, hmarked, neg_inj,
      div_eq_one_iff_eq hb.ne']
  · set W := (cornerWeights hK hX t).toAffineMap
    have hWc : Continuous W := W.continuous_of_finiteDimensional
    have hmaps : MapsTo W (Subtype.val '' {y | apexWeight hK hX (Quot.mk _ ⟨t, y⟩) ≤ b})
        (truncation (nameComplex hK) A b) := by
      rintro _ ⟨y, hy, rfl⟩
      exact vertexWeights_mk hK hX ⟨t, y⟩ ▸ hW.mapsTo hy
    have hmaps' : MapsTo (fun x => Φ (prismMap A b (W x)))
        (Subtype.val '' {y | apexWeight hK hX (Quot.mk _ ⟨t, y⟩) ≤ b})
        (collared K.space (frontier K.space) fun _ => 1) := fun x hx =>
      hQ.mapsTo (hpb.mapsTo (hmaps hx))
    refine ⟨fun x => Γ (Φ (prismMap A b (W x))), ?_, ?_, fun y _ => ?_⟩
    · refine ((hΓp.comp ((hpp.comp (hasPiecesOn_affine W _) hmaps).affine_comp Φ.toAffineMap)
        hmaps').mono (le_of_eq ?_))
      ring
    · exact hΓc.comp (hΦ.comp_continuousOn (hpc.comp hWc.continuousOn hmaps)) hmaps'
    · show Γ (Φ (prismMap A b (vertexWeights hK hX _))) = _
      rw [vertexWeights_mk]
      rfl
  -- slide back, then along segments in the pieces
  set Y := {z | apexWeight hK hX z ≤ b}
  have hfree : Y ⊆ apexFree hK hX := fun z hz h => (hz.trans_lt hb1).ne h
  have hpiece : ∀ z ∈ Y, ∃ t, (F z).1 ∈ conedPiece hK hX t ∧
      collapsePoint hK hX z ∈ conedPiece hK hX t := by
    intro z hz
    induction z using Quot.inductionOn with | _ p => ?_
    obtain ⟨t, y⟩ := p
    refine ⟨t, ?_, collapsePoint_mem hK hX (hfree hz)⟩
    have hmem : (prismMap A b (vertexWeights hK hX (Quot.mk _ ⟨t, y⟩))).1 ∈
        (nameComplex hK).stdRealization ∧
          ∀ a ∈ A, (prismMap A b (vertexWeights hK hX (Quot.mk _ ⟨t, y⟩))).1 a = 0 :=
      (hpb.mapsTo (hW.mapsTo hz)).elim (fun h => h.1) fun h => ⟨h.1.1, h.1.2.1⟩
    obtain ⟨-, -, hnn, hsum, -⟩ := mem_stdRealization_iff.1 hmem.1
    refine (namedPoint_spec hK hX ((isClosedFamily_conedTets hK hX).member_mem t) hnn hsum
      (hmem.2 _ (Finset.mem_singleton_self _)) fun j hj => prismMap_fst_eq_zero (.inr ?_)).1
    rw [vertexWeights_mk]
    exact cornerWeights_apply_eq_zero hK hX fun i e => absurd
      (Finset.mem_image.2 ⟨_, (isClosedFamily_conedTets hK hX).vtx_mem t i, e⟩) hj
  let r : ℝ × (conedGluing hK hX).space → EuclideanSpace ℝ (Fin 3) := fun q =>
    H (min (2 * q.1) 1, F q.2) +
      max (2 * q.1 - 1) 0 • (collapsePoint hK hX q.2 - (F q.2).1)
  refine ⟨r, ?_, ?_, fun z hz => ?_⟩
  · have hcol : ContinuousOn (collapsePoint hK hX) Y :=
      continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp
        ((conedCollapse hK hX).continuous.comp (continuous_inclusion hfree)))
    refine (hHc.comp (((continuousOn_const.mul continuousOn_fst).inf continuousOn_const).prodMk
      (hFc.comp continuousOn_snd fun q hq => hq.2)) fun q hq => ⟨⟨?_, min_le_right _ _⟩,
        hFb.mapsTo hq.2⟩).add ((((continuousOn_const.mul continuousOn_fst).sub
          continuousOn_const).sup continuousOn_const).smul ((hcol.comp continuousOn_snd
            fun q hq => hq.2).sub (hFc.fst.comp continuousOn_snd fun q hq => hq.2)))
    show (0 : ℝ) ≤ min (2 * q.1) 1
    exact le_min (by linarith [hq.1.1]) zero_le_one
  · rintro ⟨τ, z⟩ ⟨hτ, hz⟩
    rcases le_total (2 * τ) 1 with h | h
    · simp only [r, min_eq_left h, max_eq_right (sub_nonpos.2 h), zero_smul, add_zero]
      exact hHX ⟨⟨by linarith [hτ.1], h⟩, hFb.mapsTo hz⟩
    · obtain ⟨t, h1, h2⟩ := hpiece z hz
      simp only [r, min_eq_right h, max_eq_left (sub_nonneg.2 h), (hH _ (hFb.mapsTo hz)).2]
      exact (isConvexPieces_conedPiece hK hX).subset t ((convex_convexHull ℝ _).add_smul_sub_mem h1
        h2 ⟨sub_nonneg.2 h, by linarith [hτ.2]⟩)
  · refine ⟨?_, ?_⟩
    · show H _ + _ = Γ (F z)
      simp [(hH _ (hFb.mapsTo hz)).1]
    · show H _ + _ = collapsePoint hK hX z
      norm_num [(hH _ (hFb.mapsTo hz)).2]

end LowDimensionalTopology.Tower
