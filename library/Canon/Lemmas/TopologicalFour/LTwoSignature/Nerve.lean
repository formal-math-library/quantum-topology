/-
Fine nerves of compact metric manifolds.
-/
import Canon.Lemmas.SingularHomology.DoubledPrism
import Canon.Lemmas.TopologicalFour.LTwoSignature.NeighbourhoodRetraction

/-!
# Fine nerves of compact metric manifolds

At every scale `ε` a compact metric manifold has a finite set of vertices such that sending a
small singular simplex to the tuple of the vertices nearest to its vertices, and a tuple to a
straight simplex, are simplicial, and a small simplex is joined to its straightened image by
doubled simplices compatible with faces.  Everything moves points by less than `ε`.  The straight
simplices are retractions of convex combinations in the space of bounded sequences.

## Main definitions

* `TopologicalFour.LTwo.Nerve X ε`: this data.

## Main results

* `TopologicalFour.LTwo.exists_nerve`: it exists for compact metric manifolds with boundary.
-/

open Set Topology Metric SingularSubdivision Finset ENNReal

noncomputable section

namespace TopologicalFour.LTwo

/-- Finitely many vertices in `X` with straight simplices on them, and a homotopy from small
simplices to straight ones, all of size less than `ε`. -/
structure Nerve (X : Type) [MetricSpace X] (ε : ℝ) where
  /-- The vertices. -/
  Vertex : Type
  /-- There are finitely many. -/
  fintype : Fintype Vertex
  /-- The position of a vertex. -/
  pos : Vertex → X
  /-- A vertex near a point. -/
  near : X → Vertex
  /-- It is near. -/
  dist_pos_near : ∀ x, dist (pos (near x)) x < ε
  /-- The sets that measure smallness. -/
  cover : Set (Set X)
  /-- Their interiors cover. -/
  cover_interior : ⋃ U ∈ cover, interior U = univ
  /-- They are small. -/
  dist_lt_of_mem_cover : ∀ U ∈ cover, ∀ x ∈ U, ∀ y ∈ U, dist x y < ε
  /-- The tuples that span simplices. -/
  IsSimplex : ∀ {q : ℕ}, (Fin (q + 1) → Vertex) → Prop
  /-- They are closed under reindexing. -/
  isSimplex_comp : ∀ {q k : ℕ} {w : Fin (q + 1) → Vertex}, IsSimplex w →
    ∀ f : Fin (k + 1) → Fin (q + 1), IsSimplex (w ∘ f)
  /-- The vertices near points of one small set span one. -/
  isSimplex_of_mem : ∀ {q : ℕ} {U : Set X}, U ∈ cover → ∀ {x : Fin (q + 1) → X},
    (∀ i, x i ∈ U) → IsSimplex (near ∘ x)
  /-- The straight simplex of a tuple. -/
  realise : ∀ {q : ℕ}, (Fin (q + 1) → Vertex) → C(Splx q, X)
  /-- Straight simplices restrict to straight simplices. -/
  realise_map : ∀ {q k : ℕ} {w : Fin (q + 1) → Vertex}, IsSimplex w →
    ∀ (f : Fin (k + 1) → Fin (q + 1)) (t : Splx k),
      realise w (stdSimplex.map f t) = realise (w ∘ f) t
  /-- Their vertices are the given ones. -/
  realise_vertex : ∀ {q : ℕ} {w : Fin (q + 1) → Vertex}, IsSimplex w → ∀ i,
    realise w (vertices q i) = pos (w i)
  /-- They are small. -/
  dist_realise : ∀ {q : ℕ} {w : Fin (q + 1) → Vertex}, IsSimplex w → ∀ t i,
    dist (realise w t) (pos (w i)) < ε
  /-- The doubled simplex from a simplex to its straightened image. -/
  homotopy : ∀ n : ℕ, C(Splx n, X) → C(Splx (n + 1 + n), X)
  /-- On the first half of the vertices it is the simplex. -/
  homotopy_inl : ∀ {n : ℕ} {σ : C(Splx n, X)}, IsSmall cover σ →
    (homotopy n σ).comp (affine (doubledVertex n ∘ Sum.inl)) = σ
  /-- On the second half of the vertices it is the straightened image. -/
  homotopy_inr : ∀ {n : ℕ} {σ : C(Splx n, X)}, IsSmall cover σ →
    (homotopy n σ).comp (affine (doubledVertex n ∘ Sum.inr)) = realise (near ∘ σ ∘ vertices n)
  /-- It is compatible with faces. -/
  homotopy_face : ∀ {n : ℕ} {σ : C(Splx (n + 1), X)}, IsSmall cover σ → ∀ i : Fin (n + 2),
    (homotopy (n + 1) σ).comp (doubledFace n i) = homotopy n (σ.comp (face n i))
  /-- It stays near the simplex. -/
  dist_homotopy : ∀ {n : ℕ} {σ : C(Splx n, X)}, IsSmall cover σ → ∀ t u,
    dist (homotopy n σ t) (σ u) < ε

/-- The vertices near those of a small simplex span a simplex. -/
theorem Nerve.isSimplex_near {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) {q : ℕ}
    {σ : C(Splx q, X)} (hσ : IsSmall N.cover σ) : N.IsSimplex (N.near ∘ σ ∘ vertices q) :=
  let ⟨_, hU, h⟩ := hσ
  N.isSimplex_of_mem hU fun i => h ⟨vertices q i, rfl⟩

/-- The map with the values of `f`, when it is continuous. -/
private def bundle {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : A → B) (b : B) :
    C(A, B) :=
  open scoped Classical in if h : Continuous f then ⟨f, h⟩ else ContinuousMap.const A b

private theorem bundle_apply {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (h : Continuous f) (b : B) (a : A) : bundle f b a = f a := by
  simp [bundle, h]

/-- Weighted sums are moved along maps of the index sets. -/
private theorem sum_map_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (F : ι → κ) (t : stdSimplex ℝ ι) (y : κ → E) :
    ∑ l, stdSimplex.map F t l • y l = ∑ i, t i • y (F i) := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ F fun i => t i • y (F i)]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i hi => by
    rw [(Finset.mem_filter.1 hi).2]

/-- The projection of the doubled standard simplex to the standard simplex. -/
private def fold (n : ℕ) : Fin (n + 1 + n + 1) → Fin (n + 1) :=
  Sum.elim id id ∘ (finSumFinEquiv (m := n + 1) (n := n + 1)).symm

private theorem affine_doubledVertex_comp {j : ℕ} (n : ℕ)
    (f : Fin (j + 1) → Fin (n + 1) ⊕ Fin (n + 1)) (t : Splx j) :
    affine (doubledVertex n ∘ f) t =
      stdSimplex.map (fun i => (finSumFinEquiv (m := n + 1) (n := n + 1)) (f i)) t :=
  (map_eq_affine _ t).symm

variable {X : Type} [MetricSpace X] [CompactSpace X]

/-- A nonempty compact metric manifold, possibly with boundary, has nerves at every scale. -/
theorem exists_nerve [Nonempty X] {m : ℕ} (hX : TopManifold.IsTopologicalManifold m X) {ε : ℝ}
    (hε : 0 < ε) : Nonempty (Nerve X ε) := by
  classical
  obtain ⟨r, hr, hclose⟩ := exists_ball_retraction hX
  obtain ⟨δ', hδ', hδ⟩ := hclose (ε / 4) (by linarith)
  set δ := min δ' (ε / 4) with hδdef
  have hδpos : 0 < δ := lt_min hδ' (by linarith)
  set ι := kuratowskiEmbedding X with hι
  have hιd : ∀ x y, dist (ι x) (ι y) = dist x y := (kuratowskiEmbedding.isometry X).dist_eq
  -- what the retraction does to combinations of points near `x`
  have good : ∀ {A : Type} [TopologicalSpace A] (f : A → lp (fun _ : ℕ => ℝ) ∞) (x : X),
      Continuous f → (∀ a, f a ∈ ball (ι x) δ) →
        Continuous (fun a => r (f a)) ∧ ∀ a, dist (r (f a)) x < ε / 4 := by
    intro A _ f x hf hfb
    have hb : ∀ a, f a ∈ ball (ι x) δ' := fun a => ball_subset_ball (min_le_left _ _) (hfb a)
    exact ⟨(hδ x).1.comp_continuous hf hb, fun a => (hδ x).2 _ (hb a)⟩
  have comb : ∀ {k : ℕ} (t : Splx k) (y : Fin (k + 1) → lp (fun _ : ℕ => ℝ) ∞)
      (b : lp (fun _ : ℕ => ℝ) ∞), (∀ l, y l ∈ ball b δ) → ∑ l, t l • y l ∈ ball b δ :=
    fun t y b hy => (convex_ball b δ).sum_mem (fun i _ => t.2.1 i) (stdSimplex.sum_eq_one t)
      fun i _ => hy i
  obtain ⟨J, -, hJ, hJc⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X))
    (show 0 < δ / 4 by linarith)
  have hne : ∀ x : X, ∃ c : hJ.toFinset, dist (c : X) x < δ / 4 := fun x => by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hJc (mem_univ x))
    exact ⟨⟨c, hJ.mem_toFinset.2 hc⟩, by rw [dist_comm]; exact hxc⟩
  choose near hnear using hne
  set cover : Set (Set X) := range fun x : X => ball x (δ / 4)
  let IsS : ∀ {q : ℕ}, (Fin (q + 1) → hJ.toFinset) → Prop := fun w =>
    ∃ x : X, ∀ i, dist (w i : X) x < δ
  let R : ∀ {q : ℕ}, (Fin (q + 1) → hJ.toFinset) → Splx q → X :=
    fun w t => r (∑ i, t i • ι (w i : X))
  have hR : ∀ {q : ℕ} {w : Fin (q + 1) → hJ.toFinset} {x : X}, (∀ i, dist (w i : X) x < δ) →
      Continuous (R w) ∧ ∀ t, dist (R w t) x < ε / 4 := fun {q w x} hx =>
    good _ x (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) fun t => comb t _ _ fun i => by rw [mem_ball, hιd]; exact hx i
  let P : ∀ n, C(Splx n, X) → Splx n → Fin (n + 1 + n + 1) → lp (fun _ : ℕ => ℝ) ∞ :=
    fun n σ p l => Sum.elim (fun _ => ι (σ p)) (fun i => ι (near (σ (vertices n i)) : X))
      ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l)
  let H : ∀ n, C(Splx n, X) → Splx (n + 1 + n) → X :=
    fun n σ t => r (∑ l, t l • P n σ (stdSimplex.map (fold n) t) l)
  have small : ∀ {n : ℕ} {σ : C(Splx n, X)}, IsSmall cover σ → ∃ x : X,
      (∀ u, dist (σ u) x < δ / 4) ∧ ∀ i, dist (near (σ (vertices n i)) : X) x < δ := by
    rintro n σ ⟨_, ⟨x, rfl⟩, hσ⟩
    refine ⟨x, fun u => hσ ⟨u, rfl⟩, fun i => ?_⟩
    linarith [dist_triangle (near (σ (vertices n i)) : X) (σ (vertices n i)) x,
      hnear (σ (vertices n i)), mem_ball.1 (hσ ⟨vertices n i, rfl⟩)]
  have hH : ∀ {n : ℕ} {σ : C(Splx n, X)}, IsSmall cover σ → Continuous (H n σ) ∧
      ∃ x : X, (∀ u, dist (σ u) x < δ / 4) ∧ ∀ t, dist (H n σ t) x < ε / 4 := by
    intro n σ hσ
    obtain ⟨x, hx, hx'⟩ := small hσ
    have hc : Continuous fun t : Splx (n + 1 + n) =>
        ∑ l, t l • P n σ (stdSimplex.map (fold n) t) l := by
      refine continuous_finsetSum _ fun l _ => Continuous.smul
        ((continuous_apply l).comp continuous_subtype_val) ?_
      simp only [P]
      rcases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l with i | i
      · exact (kuratowskiEmbedding.isometry X).continuous.comp
          (σ.continuous.comp (stdSimplex.continuous_map _))
      · exact continuous_const
    have h := good _ x hc fun t => comb t _ _ fun l => by
      simp only [P]
      rcases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l with i | i
      · rw [Sum.elim_inl, mem_ball, hιd]; linarith [hx (stdSimplex.map (fold n) t)]
      · rw [Sum.elim_inr, mem_ball, hιd]; exact hx' i
    exact ⟨h.1, x, hx, h.2⟩
  have hHmap : ∀ {n j : ℕ} (σ : C(Splx n, X)) (F : Fin (j + 1) → Fin (n + 1 + n + 1))
      (t : Splx j), H n σ (stdSimplex.map F t) =
        r (∑ i, t i • P n σ (stdSimplex.map (fold n ∘ F) t) (F i)) := fun σ F t => by
    simp only [H, sum_map_smul, stdSimplex.map_comp_apply]
  refine ⟨{
    Vertex := hJ.toFinset
    fintype := inferInstance
    pos := fun c => (c : X)
    near := near
    dist_pos_near := fun x => by linarith [hnear x, min_le_right δ' (ε / 4)]
    cover := cover
    cover_interior := ?_
    dist_lt_of_mem_cover := ?_
    IsSimplex := IsS
    isSimplex_comp := fun h f => h.imp fun x hx i => hx (f i)
    isSimplex_of_mem := by
      rintro q U ⟨x, rfl⟩ y hy
      refine ⟨x, fun i => ?_⟩
      show dist (near (y i) : X) x < δ
      have h : dist (y i) x < δ / 4 := hy i
      linarith [dist_triangle (near (y i) : X) (y i) x, hnear (y i)]
    realise := fun w => bundle (R w) (w 0 : X)
    realise_map := ?_
    realise_vertex := ?_
    dist_realise := ?_
    homotopy := fun n σ => bundle (H n σ) (σ (vertices n 0))
    homotopy_inl := ?_
    homotopy_inr := ?_
    homotopy_face := ?_
    dist_homotopy := ?_ }⟩
  · exact eq_univ_of_forall fun x => mem_iUnion₂.2 ⟨_, ⟨x, rfl⟩,
      by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by linarith)⟩
  · rintro _ ⟨x, rfl⟩ y hy z hz
    linarith [dist_triangle_right y z x, mem_ball.1 hy, mem_ball.1 hz, min_le_right δ' (ε / 4)]
  · intro q k w h f t
    obtain ⟨x, hx⟩ := h
    rw [bundle_apply (hR hx).1, bundle_apply (hR (w := w ∘ f) fun i => hx (f i)).1]
    simp only [R, sum_map_smul, Function.comp_apply]
  · intro q w h i
    obtain ⟨x, hx⟩ := h
    rw [bundle_apply (hR hx).1]
    simp only [R, vertices, stdSimplex.vertex_coe, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hr _
  · intro q w h t i
    obtain ⟨x, hx⟩ := h
    rw [bundle_apply (hR hx).1]
    linarith [dist_triangle_right (R w t) (w i : X) x, (hR hx).2 t, hx i, min_le_right δ' (ε / 4)]
  · intro n σ hσ
    ext t
    rw [ContinuousMap.comp_apply, bundle_apply (hH hσ).1, affine_doubledVertex_comp, hHmap]
    simp only [P, fold, Equiv.symm_apply_apply, Sum.elim_inl,
      ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul]
    convert hr (σ t) using 4
    conv_rhs => rw [← stdSimplex.map_id_apply t]
    exact congrArg (stdSimplex.map · t) (funext fun j => by simp)
  · intro n σ hσ
    ext t
    rw [ContinuousMap.comp_apply, bundle_apply (hH hσ).1, affine_doubledVertex_comp, hHmap,
      bundle_apply (hR (w := near ∘ σ ∘ vertices n) (small hσ).choose_spec.2).1]
    simp only [P, R, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  · intro n σ hσ i
    ext t
    rw [ContinuousMap.comp_apply, bundle_apply (hH hσ).1, bundle_apply (hH (hσ.comp _)).1,
      doubledFace]
    erw [affine_doubledVertex_comp, hHmap]
    simp only [H]
    refine congrArg r (Finset.sum_congr rfl fun l _ => congrArg (_ • ·) ?_)
    have hfold : (fold (n + 1) ∘ fun l => (finSumFinEquiv (m := n + 1 + 1) (n := n + 1 + 1))
        (Sum.map i.succAbove i.succAbove ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l))) =
        i.succAbove ∘ fold n := by
      funext l
      simp only [fold, Function.comp_apply, Equiv.symm_apply_apply]
      rcases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l with j | j <;> rfl
    simp only [P, Equiv.symm_apply_apply]
    rcases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l with j | j
    · simp only [Sum.map_inl, Sum.elim_inl, ContinuousMap.comp_apply]
      refine (congrArg (fun f => ι (σ (stdSimplex.map f t))) hfold).trans ?_
      rw [← stdSimplex.map_comp_apply]
      rfl
    · simp only [Sum.map_inr, Sum.elim_inr, ContinuousMap.comp_apply]
      congr 4
      exact (stdSimplex.map_vertex _ _).symm
  · intro n σ hσ t u
    obtain ⟨hc, x, hx, hx'⟩ := hH hσ
    rw [bundle_apply hc]
    linarith [dist_triangle_right (H n σ t) (σ u) x, hx' t, hx u, min_le_right δ' (ε / 4)]

end TopologicalFour.LTwo
