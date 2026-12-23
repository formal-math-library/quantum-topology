import Canon.Lemmas.Published5.StringNet.Class
import Canon.Lemmas.Published5.StringNet.InsertionNear

/-!
# The class of a composite of a graph on a surface with graphs on annuli

A null combination of graphs stays null when graphs on annuli are inserted into the collars, and
also when its members are inserted into a collar. So the class of the composite depends only on the
classes of its parts.

## Main results

* `Published5.StringNet.Collars.sum_insertion_left`, `sum_insertion_right`: null combinations.
* `Published5.StringNet.Collars.mk_insertion_congr`: the class of the composite.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

/-- A function on graphs that kills null combinations depends only on their classes. -/
theorem SpaceWithLegs.eq_of_mk_eq {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] [Linear k C] [PivotalCategoryB C]
    {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
    {σ : SurfaceOrientation S} {U : Set S} {L : LegFamily C U} {N : Type*} [AddCommGroup N]
    [Module k N] (f : GraphWithLegs σ U L → N) (hf : ∀ {n : ℕ} {x : Fin n → k}
      {G : Fin n → GraphWithLegs σ U L} {M : List (Leg C)} {h : ℂ → S}
      {y : Fin n → (𝟙_ C ⟶ legsObj M)}, IsEmbeddedDisc σ U h →
      (∀ i, HasValue (G i).toGraphData h unitSquare M (y i)) →
      (∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare)) →
      ∑ i, x i • y i = 0 → ∑ i, x i • f (G i) = 0)
    {G G' : GraphWithLegs σ U L} (h : SpaceWithLegs.mk k G = SpaceWithLegs.mk k G') :
    f G = f G' := by
  have key : ∀ G, (Submodule.span k {c | IsNullWithLegs k σ U L c}).liftQ
      (Finsupp.linearCombination k f)
      (Submodule.span_le.2 fun c ⟨n, x, G, M, h, y, hd, hy, ha, h0, e⟩ =>
        by simpa [e] using hf hd hy ha h0) (SpaceWithLegs.mk k G) = f G := fun G => by
    refine (Submodule.liftQ_apply _ _ _).trans ?_
    rw [Finsupp.linearCombination_single, one_smul]
  rw [← key G, h, key]

namespace Collars

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [Linear k C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}
  [Fintype A] (c : Collars σ A) {V W : A → CircleValue C} {n : ℕ} {x : Fin n → k} {M : List (Leg C)}
  {y : Fin n → (𝟙_ C ⟶ legsObj M)}

/-- **Annuli in the collars of a null combination.** -/
theorem sum_insertion_left {G : Fin n → GraphWithLegs σ c.interior (c.value V)}
    (F : ∀ a, AnnulusGraph (V a) (W a)) {h : ℂ → S} (hd : IsEmbeddedDisc σ c.interior h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (collarInsertion (G i) F) = 0 := by
  have := σ.t2Space
  have hP := c.isSurfaceEmbedding_shift isCollarChange_squeezeUp
  have hd' := hP.disc hd
  have hI : ∀ a z, c.map a z ∈ (c.shift squeezeUp ∘ h) '' unitSquare → 1 / 2 < z.2 := by
    rintro a z ⟨w, hw, e⟩
    have h0 := (c.map_mem_interior a _).1 (c.shift_eq_map_iff.1 e ▸ hd.mapsTo hw)
    exact (squeezeUp.lt_symm_apply.1 h0).trans' (show (1 : ℝ) / 2 < squeezeUp 0 by
      rw [squeezeUp_apply]; norm_num)
  have hdis : Disjoint ((c.shift squeezeUp ∘ h) '' unitSquare) (c.collarGraph F).support :=
    disjoint_left.2 fun z hz hz' => by
      obtain ⟨a, w, hw, rfl⟩ := c.exists_of_mem_collarGraph F hz'
      linarith [hI a w hz, (height_of_mem_lowerGraph (F a) hw).1]
  refine SpaceWithLegs.sum_smul_mk k
    (hd'.mono (c.mapsTo_shift fun y => le_max_left _ _).image_subset)
    (fun i => (c.meetAtLegs (G i) F).hasValue_left isPiece_unitSquare hdis
      (HasValue.mapData hP.injective (hy i))) (fun i j => ?_) h0
  have := (c.meetAtLegs (G i) F).join_congr (c.meetAtLegs (G j) F)
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd')).isClosed isClosed_empty
    (by rw [image_comp]; exact AgreeOutside.mapData (ha i j)) (agreeOutside_self _ _)
    (by rwa [union_self]) (empty_disjoint _)
  rwa [union_empty] at this

/-- **A null combination inserted into one collar.** -/
theorem sum_insertion_right [DecidableEq A] (Γ : GraphWithLegs σ c.interior (c.value V))
    (F : ∀ a, AnnulusGraph (V a) (W a)) (a : A) {G : Fin n → AnnulusGraph (V a) (W a)}
    {h : ℂ → Cylinder} (hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) :
    ∑ i, x i • SpaceWithLegs.mk k (collarInsertion Γ (update F a (G i))) = 0 := by
  have := σ.t2Space
  have hd' := (c.isSurfaceEmbedding a).disc (isSurfaceAut_squeezeDown.disc hd)
  have hI : c.map a '' (heightMap squeezeDown '' {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1}) ⊆
      c.map a '' {z | z.2 ∈ Ioo (0 : ℝ) (1 / 2)} := by
    refine image_mono ?_
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨lt_min h1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  set D := c.map a ∘ heightMap squeezeDown ∘ h with hD
  have hdis : Disjoint (D '' unitSquare) (c.pushedGraph Γ).support :=
    disjoint_left.2 fun z hz hz' => by
      obtain ⟨w, hw, rfl⟩ := hI (hd'.mapsTo.image_subset hz)
      exact (c.height_of_mem_pushedGraph Γ hz').1.not_gt hw.2
  have hocc : ∀ i j, (c.collarGraph (update F a (G i))).OccursOutside
      (c.collarGraph (update F a (G j))).toGraphData (D '' unitSquare) := fun i j =>
    familyUnion_occursOutside _ c.disjoint fun b => by
      refine OccursOutside.trans ?_ (occursOutside_familyUnion (fun b => imageGraph
        (c.isSurfaceEmbedding b) (fun y _ => mem_range_self y) (lowerGraph (update F a (G j) b)))
          c.disjoint b _)
      by_cases hb : b = a
      · subst hb
        simp only [update_self]
        rw [hD, image_comp, image_comp]
        exact occursOutside_image (occursOutside_image (ha i j).1)
      · simp only [update_of_ne hb]
        exact (agreeOutside_self (imageGraph (c.isSurfaceEmbedding b) (mapsTo_univ _ univ)
          (lowerGraph (F b))) _).1
  refine SpaceWithLegs.sum_smul_mk k (hd'.mono fun z hz => ?_)
    (fun i => (c.meetAtLegs Γ _).hasValue_right isPiece_unitSquare hdis ?_) (fun i j => ?_) h0
  · obtain ⟨w, hw, rfl⟩ := hI hz
    exact (c.map_mem_interior a w).2 hw.1
  · have := familyUnion_agreeOutside (fun b => imageGraph (c.isSurfaceEmbedding b)
      (fun y _ => mem_range_self y) (lowerGraph (update F a (G i) b))) c.disjoint a
    simp only [update_self] at this
    exact hasValue_of_agreeOutside (G := imageGraph (c.isSurfaceEmbedding a) (mapsTo_univ _ univ)
      (lowerGraph (G i))) (G' := c.collarGraph (update F a (G i)))
      (c.isSurfaceEmbedding a).isOpenMap.isOpen_range.isClosed_compl ⟨this.2, this.1⟩
        (HasValue.mapData_of_injOn
        (c.isSurfaceEmbedding a).injective.injOn (subset_univ _)
          (HasValue.mapData (heightMap squeezeDown).injective (hy i)) (subset_univ _))
            isPiece_unitSquare (disjoint_left.2 fun z ⟨w, _, e⟩ hz => hz ⟨_, e⟩)
  have := (c.meetAtLegs Γ (update F a (G i))).join_congr (c.meetAtLegs Γ (update F a (G j)))
    isClosed_empty (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd')).isClosed
    (agreeOutside_self _ _) ⟨hocc i j, hocc j i⟩ (empty_disjoint _) (by rwa [union_self])
  rwa [empty_union] at this

variable {k} in
/-- **The class of the composite** depends only on the classes of its parts. -/
theorem mk_insertion_congr {Γ Γ' : GraphWithLegs σ c.interior (c.value V)}
    {F F' : ∀ a, AnnulusGraph (V a) (W a)} (hΓ : SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ')
    (hF : ∀ a, SpaceWithLegs.mk k (F a) = SpaceWithLegs.mk k (F' a)) :
    SpaceWithLegs.mk k (collarInsertion Γ F) = SpaceWithLegs.mk k (collarInsertion Γ' F') := by
  classical
  suffices h : ∀ s : Finset A, SpaceWithLegs.mk k (collarInsertion Γ' F) =
      SpaceWithLegs.mk k (collarInsertion Γ' fun a => if a ∈ s then F' a else F a) by
    refine (SpaceWithLegs.eq_of_mk_eq (fun Γ => SpaceWithLegs.mk k (collarInsertion Γ F))
      (fun hd hy ha h0 => c.sum_insertion_left k F hd hy ha h0) hΓ).trans ((h Finset.univ).trans ?_)
    simp
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have key := SpaceWithLegs.eq_of_mk_eq (fun G => SpaceWithLegs.mk k
      (collarInsertion Γ' (update (fun b => if b ∈ s then F' b else F b) a G)))
      (fun hd hy ha h0 => c.sum_insertion_right k Γ' _ a hd hy ha h0) (hF a)
    have e : ∀ t : Finset A, (∀ b, b ≠ a → (b ∈ t ↔ b ∈ s)) →
        update (fun b => if b ∈ s then F' b else F b) a (if a ∈ t then F' a else F a) =
          fun b => if b ∈ t then F' b else F b := fun t ht => funext fun b => by
      by_cases hb : b = a
      · subst hb
        rw [update_self]
      · rw [update_of_ne hb]
        simp only [ht b hb]
    have e₁ := e s fun _ _ => Iff.rfl
    have e₂ := e (insert a s) fun b hb => by simp [hb]
    rw [if_neg has] at e₁
    rw [if_pos (Finset.mem_insert_self a s)] at e₂
    simp only [e₁, e₂] at key
    exact ih.trans key

end Collars

end Published5.StringNet
