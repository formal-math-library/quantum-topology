import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Marked.EndStar
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StraightStar
import Canon.Lemmas.RefinedNotions.StringNet.Polar
import Canon.Lemmas.FurtherNotions.StringNetUnion

/-!
# Caps on the legs of a graph

In each of some disjoint discs an edge runs straight up from the centre to a vertex, where an edge
arrives from above. Where a leg of another graph ends at the start of this edge it is continued to
the centre of the disc. The vertex turns the direction of the leg.

## Main definitions

* `RefinedNotions.StringNet.capGraph`: these edges as a coloured graph.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherNotions.StringNetUnion
open scoped Manifold

universe t v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {T : Type t}
  {A V E : Type} [Fintype V] [Fintype E]

/-- The edges of a drawing are paths between their ends. -/
theorem hasPaths_toData [TopologicalSpace T] [ChartedSpace ℂ T]
    [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {U : Set T} {D : Drawing C T V E} (hD : D.IsGraph U) :
    HasPaths D.toData where
  vertex_injective := hD.vertex_injective.comp (Equiv.injective _)
  continuousOn _ := continuousOn_iff_continuous_domRestrict.2 (hD.isPLPath _).1
  edge_zero _ := (hD.edge_zero _).trans (by simp)
  edge_one _ := (hD.edge_one _).trans (by simp)
  edge_notMem _ t ht := fun ⟨_, hv⟩ => (hD.edge_mem _ t ht).2 _ hv
  mem_halfEdges i a := by
    obtain ⟨j, s⟩ := a
    obtain ⟨e, rfl⟩ := (Fintype.equivFin E).surjective j
    obtain ⟨w, rfl⟩ := (Fintype.equivFin V).surjective i
    have := hD.mem_halfEdges w (e, s)
    cases s <;> simpa [Drawing.toData] using this

variable [Preadditive C]

/-- The start of an edge of a drawing at a one-valent vertex without a colour. -/
theorem exists_source_toData (D : Drawing C T V E) {y : E}
    (hy : D.halfEdges (D.source y) = [(y, true)]) (hc : D.vertexColour (D.source y) = 0) :
    ∃ e p, D.toData.colour e = D.colour y ∧ D.toData.edge e = D.edge y ∧ D.toData.source e = p ∧
      D.toData.vertex p = D.vertex (D.source y) ∧ D.toData.halfEdges p = [(e, true)] ∧
        D.toData.vertexColour p = 0 := by
  obtain ⟨i, hi⟩ := (Fintype.equivFin V).symm.surjective (D.source y)
  refine ⟨Fintype.equivFin E y, i, by simp, by simp, by simp [← hi], congrArg D.vertex hi,
    by simp [hi, hy], ?_⟩
  rw [← hi] at hc
  change D.vertexColour ((Fintype.equivFin V).symm i) ≫ _ = 0
  rw [hc, Limits.zero_comp]

variable [PivotalCategoryB C]

/-- The heights in the disc along an edge of the cap: that from above for `true`, that from the
centre for `false`. -/
noncomputable def capHeight (b : Bool) (t : ℝ) : ℝ :=
  cond b (3 / 4 - t / 8) (1 / 2 + t / 8)

/-- The vertices and edges of the caps. The edges end at the vertex `none`. -/
noncomputable def capDrawing (h : A → ℂ → T) (Y : A → C) :
    Drawing C T (A × Option Bool) (A × Bool) where
  vertex x := h x.1 ⟨1 / 2, x.2.elim (5 / 8) fun b => capHeight b 0⟩
  edge e t := h e.1 ⟨1 / 2, capHeight e.2 t⟩
  source e := (e.1, some e.2)
  target e := (e.1, none)
  colour e := cond e.2 (Y e.1) (Y e.1)ᘁ
  halfEdges
    | (a, some b) => [((a, b), true)]
    | (a, none) => [((a, true), false), ((a, false), false)]
  vertexColour
    | (_, some _) => 0
    | (a, none) => turnOn ((Y a)ᘁ, true)

variable [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {τ : SurfaceOrientation T} {h : A → ℂ → T} (hd : ∀ a, IsEmbeddedDisc τ univ (h a))
  (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))

theorem mem_unitSquare_half {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (⟨1 / 2, s⟩ : ℂ) ∈ unitSquare :=
  ⟨by norm_num, hs⟩

include hd hdis in
/-- The vertical lines of the discs do not meet. -/
theorem eq_of_half_eq {a b : A} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (e : h a ⟨1 / 2, s⟩ = h b ⟨1 / 2, t⟩) : a = b ∧ s = t := by
  obtain rfl : a = b := by
    by_contra hab
    exact disjoint_left.1 (hdis hab) ⟨_, mem_unitSquare_half hs, rfl⟩
      ⟨_, mem_unitSquare_half ht, e.symm⟩
  exact ⟨rfl, congrArg Complex.im
    ((hd a).injOn (mem_unitSquare_half hs) (mem_unitSquare_half ht) e)⟩

theorem capHeight_mem (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    capHeight b t ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  obtain ⟨h0, h1⟩ := ht
  cases b <;> simp only [capHeight, cond_true, cond_false] <;> constructor <;> linarith

theorem elim_capHeight_mem (o : Option Bool) :
    o.elim (5 / 8) (fun b => capHeight b 0) ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  cases o with
  | none => constructor <;> norm_num
  | some b => exact capHeight_mem b ⟨le_rfl, zero_le_one⟩

theorem Icc_half_subset : Icc (1 / 2 : ℝ) (3 / 4) ⊆ Icc 0 1 :=
  Icc_subset_Icc (by norm_num) (by norm_num)

include hd hdis in
/-- The laws of a coloured graph for the caps. -/
theorem isGraph_capDrawing (Y : A → C) : (capDrawing h Y).IsGraph univ where
  vertex_injective := by
    rintro ⟨a, o⟩ ⟨b, o'⟩ e
    obtain ⟨rfl, e'⟩ := eq_of_half_eq hd hdis (Icc_half_subset (elim_capHeight_mem o))
      (Icc_half_subset (elim_capHeight_mem o')) e
    obtain _ | _ | _ := o <;> obtain _ | _ | _ := o' <;> first | rfl | norm_num [capHeight] at e'
  vertex_mem _ := mem_univ _
  isPLPath e := by
    obtain ⟨f, hf⟩ : ∃ f : ℝ →ᵃ[ℝ] ℂ, ∀ t, f t = ⟨1 / 2, capHeight e.2 t⟩ := by
      refine ⟨AffineMap.lineMap ⟨1 / 2, capHeight e.2 0⟩ ⟨1 / 2, 5 / 8⟩, fun t => ?_⟩
      rw [AffineMap.lineMap_apply_module']
      obtain ⟨a, _ | _⟩ := e <;> apply Complex.ext <;> simp [capHeight] <;> ring
    exact isPLMap_congr (isPLMap_comp_affine (hd e.1).isPLMap f fun t ht => hf t ▸
      mem_unitSquare_half (Icc_half_subset (capHeight_mem e.2 ht))) fun t _ =>
        congrArg (h e.1) (hf t).symm
  edge_zero _ := rfl
  edge_one := by
    rintro ⟨a, _ | _⟩ <;> norm_num [capDrawing, capHeight]
  edge_injOn := by
    rintro ⟨a, b⟩ s hs t ht e
    have e := (eq_of_half_eq hd hdis (Icc_half_subset (capHeight_mem b (Ioo_subset_Icc_self hs)))
      (Icc_half_subset (capHeight_mem b (Ioo_subset_Icc_self ht))) e).2
    cases b <;> simpa [capHeight] using e
  edge_mem := by
    rintro ⟨a, b⟩ t ht
    refine ⟨mem_univ _, fun ⟨a', o⟩ e => ?_⟩
    have e := (eq_of_half_eq hd hdis (Icc_half_subset (elim_capHeight_mem o))
      (Icc_half_subset (capHeight_mem b (Ioo_subset_Icc_self ht))) e).2
    obtain ⟨h0, h1⟩ := ht
    obtain _ | _ | _ := o <;> cases b <;> norm_num [capHeight] at e <;> linarith
  edge_disjoint := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hne s hs t ht e
    obtain ⟨rfl, e'⟩ := eq_of_half_eq hd hdis
      (Icc_half_subset (capHeight_mem b (Ioo_subset_Icc_self hs)))
      (Icc_half_subset (capHeight_mem b' (Ioo_subset_Icc_self ht))) e
    obtain ⟨h0, h1⟩ := hs
    obtain ⟨h0', h1'⟩ := ht
    cases b <;> cases b' <;> norm_num [capHeight] at e' hne <;> linarith
  nodup_halfEdges := by
    rintro ⟨a, _ | b⟩ <;> simp [capDrawing]
  mem_halfEdges := by
    rintro ⟨a, _ | b⟩ ⟨⟨a', b'⟩, _ | _⟩ <;> cases b' <;> simp [capDrawing, eq_comm]

variable [Fintype A]

include hd hdis in
/-- The discs at the vertices of the caps. -/
theorem exists_isStar_capDrawing (Y : A → C) (w : A × Option Bool) :
    ∃ g : ℂ → T, IsEmbeddedDisc τ univ g ∧ (capDrawing h Y).toData.IsStar g unitSquare
      (Fintype.equivFin (A × Option Bool) w) squareCentre
        ((List.range ((capDrawing h Y).halfEdges w).length).map fun i =>
          bottomPoint ((capDrawing h Y).halfEdges w).length i) := by
  have := τ.t2Space
  have hD := isGraph_capDrawing hd hdis Y
  have hlen : ((capDrawing h Y).toData.halfEdges (Fintype.equivFin (A × Option Bool) w)).length =
      ((capDrawing h Y).halfEdges w).length := by simp
  obtain ⟨a, _ | b⟩ := w
  · rw [← hlen]
    refine (hasPaths_toData hD).exists_isStar (hd a) (m := ⟨1 / 2, 5 / 8⟩)
      (w := [⟨0, 1 / 8⟩, ⟨0, -1 / 8⟩]) (ε := 1) ?_ ?_ ?_ ⟨one_pos, le_rfl⟩
      (fun i x z hx hz t ht => ?_) ?_ ?_ ?_
    · constructor <;> norm_num
    · simp [capDrawing]
    · simp [capDrawing]
    · have hs : ∀ y ∈ Icc (1 / 2 : ℝ) (3 / 4), (⟨1 / 2, y⟩ : ℂ) ∈ unitSquare := fun y hy =>
        mem_unitSquare_half (Icc_half_subset hy)
      match i with
      | 0 =>
        obtain rfl : (Fintype.equivFin (A × Bool) (a, true), false) = x := by
          simpa [capDrawing] using hx
        obtain rfl : (⟨0, 1 / 8⟩ : ℂ) = z := by simpa using hz
        have e : (⟨1 / 2, 5 / 8⟩ : ℂ) + t • (⟨0, 1 / 8⟩ : ℂ) = ⟨1 / 2, capHeight true (1 - t)⟩ := by
          apply Complex.ext <;> simp [capHeight]
          ring
        rw [e]
        exact ⟨hs _ (capHeight_mem true ⟨by linarith [ht.2], by linarith [ht.1]⟩),
          by simp [GraphData.germ, capDrawing]⟩
      | 1 =>
        obtain rfl : (Fintype.equivFin (A × Bool) (a, false), false) = x := by
          simpa [capDrawing] using hx
        obtain rfl : (⟨0, -1 / 8⟩ : ℂ) = z := by simpa using hz
        have e : (⟨1 / 2, 5 / 8⟩ : ℂ) + t • (⟨0, -1 / 8⟩ : ℂ) =
            ⟨1 / 2, capHeight false (1 - t)⟩ := by
          apply Complex.ext <;> simp [capHeight]
          ring
        rw [e]
        exact ⟨hs _ (capHeight_mem false ⟨by linarith [ht.2], by linarith [ht.1]⟩),
          by simp [GraphData.germ, capDrawing]⟩
      | i + 2 => simp at hz
    · rintro z hz rfl
      norm_num [Complex.ext_iff] at hz
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      intro hr
      obtain ⟨r, r', hr, hr', e⟩ := hr.exists_pos (by simp [Complex.ext_iff])
        (by norm_num [Complex.ext_iff])
      have := congrArg Complex.im e
      simp only [Complex.smul_im, smul_eq_mul] at this
      linarith
    · simp
  · rw [← hlen]
    refine exists_isStar_end (e := Fintype.equivFin (A × Bool) (a, b))
      (hasPaths_toData hD).vertex_injective (fun _ => hD.isPLPath _) ?_ ?_ (fun f t ht e => ?_)
      Filter.univ_mem
    · simp [capDrawing]
    · simp [capDrawing]
    · obtain ⟨⟨a', b'⟩, rfl⟩ := (Fintype.equivFin (A × Bool)).surjective f
      have e : h a' ⟨1 / 2, capHeight b' t⟩ = h a ⟨1 / 2, capHeight b 0⟩ := by
        simpa [capDrawing] using e
      obtain ⟨rfl, e'⟩ := eq_of_half_eq hd hdis (Icc_half_subset (capHeight_mem b' ht))
        (Icc_half_subset (capHeight_mem b ⟨le_rfl, zero_le_one⟩)) e
      obtain ⟨h0, h1⟩ := ht
      cases b <;> cases b' <;> norm_num [capHeight] at e' ⊢ <;> linarith

/-- The caps as a coloured graph. -/
noncomputable def capGraph (Y : A → C) : ColouredGraph C τ (univ : Set T) :=
  (capDrawing h Y).toGraph (isGraph_capDrawing hd hdis Y) fun w => by
    simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
      Function.comp_def] using exists_isStar_capDrawing hd hdis Y w

/-- The points of the caps. -/
theorem exists_of_mem_support_capGraph {Y : A → C} {x : T}
    (hx : x ∈ (capGraph hd hdis Y).support) :
    ∃ a, ∃ s ∈ Icc (1 / 2 : ℝ) (3 / 4), h a ⟨1 / 2, s⟩ = x := by
  rcases hx with ⟨i, rfl⟩ | hx
  · exact ⟨_, _, elim_capHeight_mem ((Fintype.equivFin (A × Option Bool)).symm i).2, rfl⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, _, capHeight_mem ((Fintype.equivFin (A × Bool)).symm j).2 ht, rfl⟩

/-- The edges of the caps. -/
theorem exists_edge_capGraph (Y : A → C) (a : A) (b : Bool) : ∃ e p,
    (capGraph hd hdis Y).colour e = cond b (Y a) (Y a)ᘁ ∧
      (capGraph hd hdis Y).edge e = (fun t => h a ⟨1 / 2, capHeight b t⟩) ∧
        (capGraph hd hdis Y).source e = p ∧
          (capGraph hd hdis Y).vertex p = h a ⟨1 / 2, capHeight b 0⟩ ∧
            (capGraph hd hdis Y).halfEdges p = [(e, true)] ∧
              (capGraph hd hdis Y).vertexColour p = 0 :=
  exists_source_toData (capDrawing h Y) (y := (a, b)) rfl rfl

/-- The path from the centre of a disc straight up. -/
noncomputable def ray (h : A → ℂ → T) (a : A) (t : ℝ) : T :=
  h a (AffineMap.lineMap squareCentre (rim (5 / 8)) t)

omit [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
theorem ray_apply (h : A → ℂ → T) (a : A) (t : ℝ) : ray h a t = h a ⟨1 / 2, 1 / 2 + t / 2⟩ :=
  congrArg (h a) (lineMap_rim t)

omit [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
theorem ray_zero (h : A → ℂ → T) (a : A) : ray h a 0 = h a squareCentre := by
  rw [ray, AffineMap.lineMap_apply_zero]

/-- The caps leave the centres of the discs. -/
theorem isMarkedGraph_capGraph (Y : A → C) : IsMarkedGraph (range fun a => h a squareCentre) (ray h)
    (fun a => (Y a)ᘁ) (capGraph hd hdis Y).toGraphData where
  leg a := by
    obtain ⟨e, p, hc, he, -, hp, hh, h0⟩ := exists_edge_capGraph hd hdis Y a false
    refine ⟨p, e, hp.trans ?_, hh, h0, hc, 1 / 4, by constructor <;> norm_num, fun t => 4 * t,
      by simp, fun s _ t _ h => by simpa using h, by fun_prop, fun t ht => ?_, fun t ht => ?_⟩
    · rw [ray_apply]
      simp [capHeight]
    · constructor <;> linarith [ht.1, ht.2]
    · rw [he, ray_apply]
      simp only [capHeight, cond_false]
      congr 2
      ring
  mem_range x hx _ := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, ray_zero h a⟩

end RefinedNotions.StringNet
