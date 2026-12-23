import Canon.Bridge.Proofs.KneserMilnor.Count.CircleCell
import Canon.Bridge.Proofs.KneserMilnor.Count.Partners
import Canon.Bridge.Proofs.KneserMilnor.Count.Rim
import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Basic

/-!
# The corners that normal traces of nested stages cut off

What is known of the arcs of one transverse function holds for each of meshed nested stages.  It
holds for two stages at once as well: their edges are disjoint, so minus the product of their
functions is one transverse function with both traces.  So the arcs of all stages are nested at
each corner.

## Main results

* `Canon.Chartwise.IsNestedStages.exists_pair`: two stages as one transverse function.
* `Canon.Chartwise.IsNestedStages.exists_mem_side`, `exists_mem_edge`,
  `exists_mem_edge_tetrahedron`: with disc pieces every trace and every piece reaches an edge.
* `Canon.Chartwise.IsNestedStages.existsUnique_partner`, `partner_between`,
  `reflTransGen_arePartners`.
-/

open Set Metric Topology Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise.IsNestedStages

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : ℕ → N → ℝ} {n i j k : ℕ} {s T : Finset E}

/-- Minus the product of two stages read on the complex is smooth near it. -/
theorem isSmoothNear_neg_mul (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) (hi : i ≤ n)
    (hk : k ≤ n) : IsSmoothNear K fun x => -(h i (φ x) * h k (φ x)) :=
  let ⟨U, hU, hKU, hUd⟩ := hc.isSmoothNear hm hi
  let ⟨V, hV, hKV, hVd⟩ := hc.isSmoothNear hm hk
  ⟨U ∩ V, hU.inter hV, subset_inter hKU hKV,
    ((hUd.mono inter_subset_left).mul (hVd.mono inter_subset_right)).neg⟩

/-- Minus the product of two stages is transverse to the complex. -/
theorem isTransverseTo_neg_mul (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) (hik : i ≠ k)
    (hi : i ∈ Finset.Icc 1 n) (hk : k ∈ Finset.Icc 1 n) :
    IsTransverseTo K fun x => -(h i (φ x) * h k (φ x)) := fun s hs x hx h0 => by
  have hxK := K.convexHull_subset_space hs hx
  have hin := (Finset.mem_Icc.1 hi).2
  have hkn := (Finset.mem_Icc.1 hk).2
  have hd : ∀ {m}, m ≤ n → DifferentiableAt ℝ (fun x => h m (φ x)) x := fun hm' =>
    ((hc.isSmoothNear hm hm').contDiffAt hxK).differentiableAt (by simp)
  rcases mul_eq_zero.1 (neg_eq_zero.1 h0) with hx0 | hx0
  · have hne : h k (φ x) ≠ 0 := fun e => hik (hc.index_eq hin hkn hx0 e)
    obtain ⟨v, hv, hv'⟩ := hm.isTransverseTo i hi s hs x hx hx0
    refine ⟨v, hv, ?_⟩
    rw [fderiv_fun_neg, fderiv_fun_mul (hd hin) (hd hkn)]
    simpa [hx0, hne, Function.comp_def] using hv'
  · have hne : h i (φ x) ≠ 0 := fun e => hik (hc.index_eq hin hkn e hx0)
    obtain ⟨v, hv, hv'⟩ := hm.isTransverseTo k hk s hs x hx hx0
    refine ⟨v, hv, ?_⟩
    rw [fderiv_fun_neg, fderiv_fun_mul (hd hin) (hd hkn)]
    simpa [hx0, hne, Function.comp_def] using hv'

/-- A component of the zeros of two stages in a face is one of either. -/
theorem connectedComponentIn_neg_mul (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hik : i ≠ k) (hi : i ≤ n) (hk : k ≤ n) (hs : s ∈ K.faces) {a : E} (ha : h i (φ a) = 0) :
    connectedComponentIn ({x | -(h i (φ x) * h k (φ x)) = 0} ∩ convexHull ℝ (s : Set E)) a =
      connectedComponentIn ({x | h i (φ x) = 0} ∩ convexHull ℝ (s : Set E)) a := by
  by_cases has : a ∈ convexHull ℝ (s : Set E)
  swap
  · rw [connectedComponentIn_eq_empty fun h' => has h'.2,
      connectedComponentIn_eq_empty fun h' => has h'.2]
  refine Subset.antisymm ?_ (connectedComponentIn_mono a fun x hx =>
    ⟨by simp [show h i (φ x) = 0 from hx.1], hx.2⟩)
  set S := convexHull ℝ (s : Set E)
  set C := connectedComponentIn ({x | -(h i (φ x) * h k (φ x)) = 0} ∩ S) a
  have hcl : ∀ {m}, m ≤ n → IsClosed ({x | h m (φ x) = 0} ∩ S) := fun hm' => by
    rw [inter_comm]
    exact ((hc.isSmoothNear hm hm').continuousOn.mono (K.convexHull_subset_space hs)
      ).preimage_isClosed_of_isClosed (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
        isClosed_singleton
  have haC : a ∈ C := mem_connectedComponentIn ⟨by simp [ha], has⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn haC
    ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (hcl hi) (hcl hk) (fun x hx => ?_) ?_).resolve_right fun h' =>
        hik (hc.index_eq hi hk ha (h' haC).1))
  · obtain ⟨h0, hxS⟩ := connectedComponentIn_subset _ _ hx
    exact (mul_eq_zero.1 (neg_eq_zero.1 h0)).imp (fun h' => ⟨h', hxS⟩) fun h' => ⟨h', hxS⟩
  · exact eq_empty_of_forall_notMem fun x hx => hik (hc.index_eq hi hk hx.2.1.1 hx.2.2.1)

/-- Partners for two stages are partners for either. -/
theorem arePartners_neg_mul_iff (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) (hik : i ≠ k)
    (hi : i ≤ n) (hk : k ≤ n) (hs : s ∈ K.faces) {a b : E} (ha : h i (φ a) = 0) :
    ArePartners (fun _ x => -(h i (φ x) * h k (φ x))) 1 s a b ↔
      ArePartners (fun m => h m ∘ φ) i s a b := by
  show _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
  simp only [Function.comp_apply, hc.connectedComponentIn_neg_mul hm hik hi hk hs ha]

/-- The traces of two stages together are normal. -/
theorem hasNormalTrace_neg_mul (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun m => h m ∘ φ) n) (hik : i ≠ k) (hi : i ∈ Finset.Icc 1 n)
    (hk : k ∈ Finset.Icc 1 n) :
    KneserMilnor.HasNormalTrace K fun x => -(h i (φ x) * h k (φ x)) := by
  intro _ _ s hs h3 p hp q hq hpq a ha b hb hab
  have hin := (Finset.mem_Icc.1 hi).2
  have hkn := (Finset.mem_Icc.1 hk).2
  rcases mul_eq_zero.1 (neg_eq_zero.1 ha.1) with ha0 | ha0
  · rw [hc.connectedComponentIn_neg_mul hm hik hin hkn hs ha0] at hab
    exact hN i hi s hs h3 p hp q hq hpq a ⟨ha0, ha.2⟩ b hb hab
  · simp only [mul_comm (h i (φ _))] at hab
    rw [hc.connectedComponentIn_neg_mul hm hik.symm hkn hin hs ha0] at hab
    exact hN k hk s hs h3 p hp q hq hpq a ⟨ha0, ha.2⟩ b hb hab

/-- Two stages, equal or not, are one transverse function with the traces of both. -/
theorem exists_pair (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun m => h m ∘ φ) n) (hi : i ∈ Finset.Icc 1 n)
    (hk : k ∈ Finset.Icc 1 n) :
    ∃ f : E → ℝ, IsTransverseTo K f ∧ IsSmoothNear K f ∧ KneserMilnor.HasNormalTrace K f ∧
      (∀ x, f x = 0 ↔ h i (φ x) = 0 ∨ h k (φ x) = 0) ∧
      ∀ l, (l = i ∨ l = k) → ∀ s ∈ K.faces, ∀ a b, h l (φ a) = 0 →
        (ArePartners (fun _ => f) 1 s a b ↔ ArePartners (fun m => h m ∘ φ) l s a b) := by
  rcases eq_or_ne i k with rfl | hik
  · exact ⟨h i ∘ φ, hm.isTransverseTo i hi, hc.isSmoothNear hm (Finset.mem_Icc.1 hi).2,
      fun _ _ => hN i hi, fun x => (or_self_iff).symm, by rintro l (rfl | rfl) <;>
        exact fun _ _ _ _ _ => Iff.rfl⟩
  have hin := (Finset.mem_Icc.1 hi).2
  have hkn := (Finset.mem_Icc.1 hk).2
  refine ⟨_, hc.isTransverseTo_neg_mul hm hik hi hk, hc.isSmoothNear_neg_mul hm hin hkn,
    hc.hasNormalTrace_neg_mul hm hN hik hi hk, fun x => by simp, ?_⟩
  rintro l (rfl | rfl) s hs a b ha
  · exact hc.arePartners_neg_mul_iff hm hik hin hkn hs ha
  · simp only [mul_comm (h i (φ _))]
    exact hc.arePartners_neg_mul_iff hm hik.symm hkn hin hs ha

variable [FiniteDimensional ℝ E]

/-- With disc pieces every component of the trace of a stage on a triangle meets the sides. -/
theorem exists_mem_side [T2Space N] [IsManifold (𝓡 3) ∞ N] (hc : IsNestedStages O h n)
    (hKO : φ '' K.space ⊆ O) (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n)
    (hj : j ∈ Finset.Icc 1 n) (hs : s ∈ K.faces) (h3 : s.card = 3) {x : E}
    (hx : x ∈ {z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) :
    ∃ y ∈ connectedComponentIn ({z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x,
      ∃ p ∈ s, y ∈ convexHull ℝ ((s : Set E) \ {p}) := by
  by_contra! hoff
  have hjn := (Finset.mem_Icc.1 hj).2
  obtain ⟨V, U, F, hV, hVc, -, -, hUV, hF, hFi, hFK, hcomp, -⟩ :=
    KneserMilnor.exists_cell_of_trace_circle hm.isMesh (hc.isSmoothNear hm hjn)
      (hm.isTransverseTo j hj)
      (fun u hu => hc.subset_interior hm hjn (show h j u = 0 from hu).ge) hs h3 hx hoff
      fun T hT h4 hsT => hD j hj T hT h4 x ⟨hx.1, convexHull_mono (Finset.coe_subset.2 hsT) hx.2⟩
  exact hc.not_component_subset_cell hjn hx.1 hV hVc hF hFi (fun v hv => hKO (hFK hv))
    (hcomp.trans (image_mono hUV))

variable [DecidableEq E]

/-- Every component of a trace on a triangle reaches an edge. -/
theorem exists_mem_edge [T2Space N] [IsManifold (𝓡 3) ∞ N] (hc : IsNestedStages O h n)
    (hKO : φ '' K.space ⊆ O) (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n)
    (hj : j ∈ Finset.Icc 1 n) (hs : s ∈ K.faces) (h3 : s.card = 3) {x : E}
    (hx : x ∈ {z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) :
    ∃ a ∈ connectedComponentIn ({z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x,
      ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q := by
  obtain ⟨y, hy, hp⟩ := hc.exists_mem_side hKO hm hD hj hs h3 hx
  simp only [← Finset.coe_erase] at hp
  exact ⟨y, hy, (KneserMilnor.exists_side_iff h3 y).1 hp⟩

/-- Every piece in a tetrahedron reaches an edge. -/
theorem exists_mem_edge_tetrahedron [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hc : IsNestedStages O h n) (hKO : φ '' K.space ⊆ O) (hm : IsMeshed K φ h n)
    (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj : j ∈ Finset.Icc 1 n) (hT : T ∈ K.faces)
    (h4 : T.card = 4) {x : E} (hx : x ∈ {z | h j (φ z) = 0} ∩ convexHull ℝ (T : Set E)) :
    ∃ a ∈ connectedComponentIn ({z | h j (φ z) = 0} ∩ convexHull ℝ (T : Set E)) x,
      ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ a ∈ segment ℝ p q := by
  obtain ⟨e, he⟩ := hD j hj T hT h4 x hx
  obtain ⟨v, hv, hyv⟩ := (he ⟨1, by simp⟩).2 (by simp)
  rw [← Finset.coe_erase] at hyv
  have h3 : (T.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, h4]
  obtain ⟨a, ha, p, hp, q, hq, hpq, hapq⟩ := hc.exists_mem_edge hKO hm hD hj
    (K.down_closed hT (Finset.erase_subset v T) (Finset.card_pos.1 (by omega))) h3
    ⟨(connectedComponentIn_subset _ _ (e _).2).1, hyv⟩
  exact ⟨a, (connectedComponentIn_eq (e _).2).ge (connectedComponentIn_mono _
    (inter_subset_inter_right _ (convexHull_mono (Finset.coe_subset.2 (T.erase_subset v)))) ha),
    p, Finset.mem_of_mem_erase hp, q, Finset.mem_of_mem_erase hq, hpq, hapq⟩

/-- A zero on a side of a triangle has exactly one partner. -/
theorem existsUnique_partner (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hj : j ∈ Finset.Icc 1 n) (hs : s ∈ K.faces) (h3 : s.card = 3) {p q a : E} (hp : p ∈ s)
    (hq : q ∈ s) (hne : p ≠ q) (ha : a ∈ {z | h j (φ z) = 0} ∩ segment ℝ p q) :
    ∃! b, ArePartners (fun i => h i ∘ φ) j s a b :=
  KneserMilnor.existsUnique_partner (hm.isTransverseTo j hj)
    (hc.isSmoothNear hm (Finset.mem_Icc.1 hj).2) hs h3 hp hq hne ha

/-- **Nesting at a corner**: of two arcs from one side to two others, the one starting nearer a
corner across which the other turns ends on the other side of this corner, nearer it. -/
theorem partner_between (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hi : i ∈ Finset.Icc 1 n)
    (hk : k ∈ Finset.Icc 1 n) {p q r : E} (hs : ({p, q, r} : Finset E) ∈ K.faces) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) {a a₂ b b₂ : E} (ha₂ : a₂ ∈ segment ℝ p q)
    (ha : a ∈ segment ℝ p a₂) (hne : a ≠ a₂) (hab : ArePartners (fun i => h i ∘ φ) i {p, q, r} a b)
    (hab₂ : ArePartners (fun i => h i ∘ φ) k {p, q, r} a₂ b₂) (hb₂ : b₂ ∈ segment ℝ p r) :
    b ∈ segment ℝ p r ∧ b ∈ segment ℝ p b₂ ∧ b ≠ b₂ := by
  obtain ⟨f, hf, hd, hNf, -, hpart⟩ := hc.exists_pair hm hN hi hk
  exact KneserMilnor.partner_between hf hd hNf hs hpq hpr hqr ha₂ ha hne
    ((hpart i (.inl rfl) _ hs a b hab.eq_zero.1).2 hab)
    ((hpart k (.inr rfl) _ hs a₂ b₂ hab₂.eq_zero.1).2 hab₂) hb₂

/-- The rim of a piece is a chain of arcs: its zeros on edges are linked by partners. -/
theorem reflTransGen_arePartners (hc : IsNestedStages O h n)
    (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n)
    (hj : j ∈ Finset.Icc 1 n) (hT : T ∈ K.faces) (h4 : T.card = 4) {a b : E}
    (ha : ∃ t ∈ K.faces, t.card = 2 ∧ a ∈ convexHull ℝ (t : Set E))
    (hb : ∃ t ∈ K.faces, t.card = 2 ∧ b ∈ convexHull ℝ (t : Set E))
    (hab : b ∈ connectedComponentIn ({z | h j (φ z) = 0} ∩ convexHull ℝ (T : Set E)) a) :
    Relation.ReflTransGen
      (fun x y => ∃ s ∈ K.faces, s.card = 3 ∧ s ⊆ T ∧ ArePartners (fun i => h i ∘ φ) j s x y)
      a b := by
  have haT := connectedComponentIn_nonempty_iff.1 ⟨b, hab⟩
  obtain ⟨e, he⟩ := hD j hj T hT h4 a haT
  exact KneserMilnor.reflTransGen_of_rim (hm.isTransverseTo j hj)
    (hc.isSmoothNear hm (Finset.mem_Icc.1 hj).2) hT h4 ⟨haT.1, ha⟩
    ⟨(connectedComponentIn_subset _ _ hab).1, hb⟩ e he hab

end Canon.Chartwise.IsNestedStages
