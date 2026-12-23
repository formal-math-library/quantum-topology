import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Gray

/-!
# Duals of graded 2-vector spaces

Over a group every object has duals: the dual vertex reverses the list and inverts the degrees,
and each zigzag is isomorphic to an identity by a cell that sends paths to paths.  Over a monoid,
an object with a vertex that has no inverse degree has no dual.

## Main results

* `ShortProofs.GradedPaths.hasDuals`: duals over a group.
* `ShortProofs.GradedPaths.not_hasDuals`: no duals when some degree has no right inverse.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

section Monoid

variable {k M : Type} [Monoid M] [Field k] {X Y Z : Space k M}

theorem paths_eqToHom_comp {X' : Space k M} (e : X = X') (f : X' ⟶ Y) :
    (eqToHom e ≫ f).paths = f.paths := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

theorem paths_comp_eqToHom {Y' : Space k M} (f : X ⟶ Y) (e : Y = Y') :
    (f ≫ eqToHom e).paths = f.paths := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

theorem mem_comp_eqToHom {Y' : Space k M} {f : X ⟶ Y} {e : Y = Y'} {g : Y' ⟶ Z} {x : Path M} :
    x ∈ (f ≫ eqToHom e ≫ g).paths ↔
      ∃ p ∈ f.paths, ∃ q ∈ g.paths, tip p.1 p.2 = q.1 ∧ join p q = x := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact ⟨exists_join, fun ⟨p, hp, q, hq, h, e⟩ => e ▸ join_mem_comp hp hq h⟩

theorem mem_zigzag {A A' B B' : Space k M} {a : X = A} {f : A ⟶ A'} {e : A' = B} {g : B ⟶ B'}
    {b : B' = Y} {x : Path M} :
    x ∈ (eqToHom a ≫ f ≫ eqToHom e ≫ g ≫ eqToHom b).paths ↔
      ∃ p ∈ f.paths, ∃ q ∈ g.paths, tip p.1 p.2 = q.1 ∧ join p q = x := by
  subst a b
  rw [paths_eqToHom_comp, eqToHom_refl, Category.comp_id]
  exact mem_comp_eqToHom

/-- A 1-morphism with one path from each vertex to itself is isomorphic to the identity. -/
theorem nonempty_iso_id {F : X ⟶ X} (φ : Vertex M → Path M) (h₁ : ∀ v ∈ X.pts, (φ v).1 = v)
    (h₂ : ∀ v ∈ X.pts, tip (φ v).1 (φ v).2 = v)
    (h : ∀ x, x ∈ F.paths ↔ ∃ v ∈ X.pts, φ v = x) : Nonempty (F ≅ 𝟙 X) := by
  have hψ : ∀ v ∈ X.pts, (v, []) ∈ (𝟙 X : X ⟶ X).paths := fun v hv => mem_id.2 ⟨hv, rfl⟩
  have hφ : ∀ v ∈ X.pts, φ v ∈ F.paths := fun v hv => (h _).2 ⟨v, hv, rfl⟩
  have iφ : Set.InjOn φ X.pts := fun v hv w hw e => by rw [← h₁ v hv, e, h₁ w hw]
  have iψ : Set.InjOn (fun v : Vertex M => ((v, []) : Path M)) X.pts :=
    fun v _ w _ e => congrArg Prod.fst e
  refine ⟨⟨swapCell X.pts φ (fun v => (v, [])) hφ hψ h₁ h₂,
    swapCell X.pts (fun v => (v, [])) φ hψ hφ (fun v hv => (h₁ v hv).symm)
      (fun v hv => (h₂ v hv).symm), eq_of_sends fun x hx => ?_, eq_of_sends fun x hx => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := (h x).1 hx
    exact ⟨_, (sends_swapCell iφ hv).comp (sends_swapCell iψ hv), sends_eqToHom rfl hx⟩
  · rcases x with ⟨v, l⟩
    obtain ⟨hv, hn⟩ := mem_id.1 hx
    obtain rfl : l = [] := hn
    exact ⟨_, (sends_swapCell iψ hv).comp (sends_swapCell iφ hv), sends_eqToHom rfl hx⟩

/-- A 1-morphism without paths is not isomorphic to the identity of a nonempty object. -/
theorem isEmpty_iso_id {F : X ⟶ X} {v : Vertex M} (hv : v ∈ X.pts) (hF : F.paths = ∅) :
    IsEmpty (F ≅ 𝟙 X) := by
  refine ⟨fun e => one_ne_zero (α := k) ?_⟩
  calc (1 : k) = mat (𝟙 (𝟙 X)) (v, []) (v, []) := by
        rw [mat_id, if_pos ⟨rfl, mem_id.2 ⟨hv, rfl⟩⟩]
    _ = mat (e.inv ≫ e.hom) (v, []) (v, []) := by rw [e.inv_hom_id]
    _ = 0 := by rw [mat_comp, hF, Finset.sum_empty]

/-- An object with a vertex whose degree has no right inverse has no right dual. -/
theorem not_hasDuals {m : M} (hm : ∀ m', m * m' ≠ 1) : ¬ (gray k M).HasDuals := by
  intro h
  let x : Space k M := ⟨1, {[(0, m)]}, by simp⟩
  obtain ⟨⟨y, ev, coev, he, -⟩, -⟩ := h (i := 0) (j := 0) (x : (gray k M).hom 0 0)
  have hc : (show Span (unitSpace k M) (tensor x y) from coev).paths = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    have h₁ : c.1 = [] := Finset.mem_singleton.1 (Span.src_mem _ c hc)
    obtain ⟨p, hp, q, -, e⟩ := mem_tensor.1 (Span.tgt_mem _ c hc)
    obtain rfl : p = [(0, m)] := Finset.mem_singleton.1 hp
    have h₂ := Span.deg_eq _ c hc
    rw [← e, h₁, deg_append] at h₂
    exact hm (deg q) (by simpa [deg] using h₂)
  refine (isEmpty_iso_id (Finset.mem_singleton_self [(0, m)]) ?_).false he.some
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨p, hp, -⟩ := mem_zigzag.1 hz
  obtain ⟨-, -, q, hq, -⟩ := (rightSpread x).mem_span.1 hp
  simp [hc] at hq

end Monoid

variable {k G : Type} [Group G] [Field k]

/-- The dual vertex: the reversed list with inverted degrees. -/
def dualVertex (v : Vertex G) : Vertex G := v.reverse.map fun s => (s.1, s.2⁻¹)

theorem dualVertex_dualVertex (v : Vertex G) : dualVertex (dualVertex v) = v := by
  simp [dualVertex, List.map_reverse, Function.comp_def]

theorem dualVertex_injective : Function.Injective (dualVertex (G := G)) :=
  fun v w h => by rw [← dualVertex_dualVertex v, h, dualVertex_dualVertex]

theorem deg_dualVertex (v : Vertex G) : deg (dualVertex v) = (deg v)⁻¹ := by
  simp [deg, dualVertex, List.prod_inv_reverse, List.map_reverse, Function.comp_def]

theorem length_dualVertex (v : Vertex G) : (dualVertex v).length = v.length := by
  simp [dualVertex]

/-- The dual object. -/
def dual (X : Space k G) : Space k G :=
  ⟨X.len, X.pts.image dualVertex, by
    simp only [Finset.mem_image]
    rintro _ ⟨v, hv, rfl⟩
    rw [length_dualVertex, X.length_eq v hv]⟩

omit [Field k] in
theorem dual_dual (X : Space k G) : dual (dual X) = X := by
  refine Space.ext rfl ?_
  simp only [dual, Finset.image_image]
  simpa [Function.comp_def] using Finset.image_congr (s := X.pts)
    (fun v _ => dualVertex_dualVertex v) |>.trans Finset.image_id'

/-- The evaluation: one step from each dual pair of vertices. -/
def evSpan (X : Space k G) : tensor (dual X) X ⟶ unitSpace k G where
  steps := 1
  paths := X.pts.image fun v => (dualVertex v ++ v, [(0, [])])
  length_eq := by simp
  src_mem := by
    simp only [Finset.mem_image]
    rintro _ ⟨v, hv, rfl⟩
    exact mem_tensor.2 ⟨_, Finset.mem_image_of_mem _ hv, v, hv, rfl⟩
  tgt_mem := by simp [tip, unitSpace]
  deg_eq := by
    simp only [Finset.mem_image]
    rintro _ ⟨v, -, rfl⟩
    simp [tip, deg_append, deg_dualVertex, show deg ([] : Vertex G) = 1 from rfl]

/-- The coevaluation: one step to each pair of a vertex and its dual. -/
def coevSpan (X : Space k G) : unitSpace k G ⟶ tensor X (dual X) where
  steps := 1
  paths := X.pts.image fun v => ([], [(0, v ++ dualVertex v)])
  length_eq := by simp
  src_mem := by simp [unitSpace]
  tgt_mem := by
    simp only [Finset.mem_image]
    rintro _ ⟨v, hv, rfl⟩
    exact mem_tensor.2 ⟨v, hv, _, Finset.mem_image_of_mem _ hv, rfl⟩
  deg_eq := by
    simp only [Finset.mem_image]
    rintro _ ⟨v, -, rfl⟩
    simp [tip, deg_append, deg_dualVertex, show deg ([] : Vertex G) = 1 from rfl]

omit [Group G] in
theorem append_cases {u v w u' v' w' : Vertex G} (e : u ++ v ++ w = u' ++ v' ++ w')
    (h₁ : u.length = u'.length) (h₂ : v.length = v'.length) : u = u' ∧ v = v' ∧ w = w' := by
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨hu, e'⟩ := List.append_inj e h₁
  exact ⟨hu, List.append_inj e' h₂⟩

theorem isDualPair_dual (X : Space k G) :
    (gray k G).IsDualPair (i := 0) (j := 0) X (dual X) := by
  refine ⟨evSpan X, coevSpan X,
    nonempty_iso_id (fun v => (v, [(0, v ++ dualVertex v ++ v), (0, v)])) (fun v _ => rfl)
      (fun v _ => rfl) fun x => ?_,
    nonempty_iso_id (fun w => (w, [(0, w ++ dualVertex w ++ w), (0, w)])) (fun w _ => rfl)
      (fun w _ => rfl) fun x => ?_⟩
  · refine mem_zigzag.trans ?_
    constructor
    · rintro ⟨p, hp, q, hq, h, rfl⟩
      obtain ⟨s, hs, c, hc, rfl⟩ := (rightSpread X).mem_span.1 hp
      obtain ⟨t, ht, d, hd, rfl⟩ := (leftSpread X).mem_span.1 hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hd
      replace h : v ++ dualVertex v ++ s = t ++ dualVertex u ++ u := by
        simpa [push, tip, List.append_assoc] using h
      obtain ⟨rfl, h₂, rfl⟩ := append_cases h ((X.length_eq v hv).trans (X.length_eq t ht).symm)
        (by rw [length_dualVertex, length_dualVertex, X.length_eq v hv, X.length_eq u hu])
      obtain rfl := dualVertex_injective h₂
      exact ⟨v, hv, by simp [push, join, List.append_assoc]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, (rightSpread X).push_mem hv (Finset.mem_image_of_mem _ hv), _,
        (leftSpread X).push_mem hv (Finset.mem_image_of_mem _ hv),
        by simp [push, tip, List.append_assoc], by simp [push, join, List.append_assoc]⟩
  · refine mem_zigzag.trans ?_
    constructor
    · rintro ⟨p, hp, q, hq, h, rfl⟩
      obtain ⟨s, hs, c, hc, rfl⟩ := (leftSpread (dual X)).mem_span.1 hp
      obtain ⟨t, ht, d, hd, rfl⟩ := (rightSpread (dual X)).mem_span.1 hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hd
      have ls : s.length = X.len := (dual X).length_eq s hs
      replace h : s ++ v ++ dualVertex v = dualVertex u ++ u ++ t := by
        simpa [push, tip, List.append_assoc] using h
      obtain ⟨rfl, rfl, rfl⟩ := append_cases h
        (by rw [ls, length_dualVertex, X.length_eq u hu])
        ((X.length_eq v hv).trans (X.length_eq u hu).symm)
      exact ⟨dualVertex v, Finset.mem_image_of_mem _ hv,
        by simp [push, join, List.append_assoc, dualVertex_dualVertex]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨_, (leftSpread (dual X)).push_mem hw (Finset.mem_image_of_mem _ hv), _,
        (rightSpread (dual X)).push_mem hw (Finset.mem_image_of_mem _ hv),
        by simp [push, tip, List.append_assoc],
        by simp [push, join, List.append_assoc, dualVertex_dualVertex]⟩

variable (k G) in
/-- Every graded 2-vector space over a group has a left and a right dual. -/
theorem hasDuals : (gray k G).HasDuals := fun {i j} (x : Space k G) => by
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  refine ⟨⟨dual x, isDualPair_dual x⟩, dual x, ?_⟩
  simpa [dual_dual] using isDualPair_dual (dual x)

end ShortProofs.GradedPaths
