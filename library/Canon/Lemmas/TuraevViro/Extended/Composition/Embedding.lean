/-
Labelled states of a complex inside a larger one.
-/
import Canon.Lemmas.TuraevViro.Extended.Composition.StateMaps

/-!
# Labelled states and increasing embeddings of complexes

An increasing map of vertices that carries the simplices of `L` to simplices of `L''` restricts
the labelled states of `L''` to `L` and preserves the weights of the tetrahedra.  A product over
a set covered by two injective images is the product of the two products when the factors of the
common points multiply.

## Main definitions

* `TuraevViro.RelativeComplex.mapTetrahedron`: the image of an ordered tetrahedron.
* `TuraevViro.RelativeComplex.LabelledState.restrict`: restriction of a labelled state.

## Main results

* `TuraevViro.RelativeComplex.exists_mapEdge_eq`, `exists_mapTriangle_eq`,
  `exists_mapTetrahedron_eq`: preimages of ordered simplices.
* `TuraevViro.RelativeComplex.tetrahedronWeight_mapTetrahedron`: weights are preserved.
* `TuraevViro.prod_eq_mul_of_cover`: the product over a covered set.
-/

universe w v u

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex

/-- A product over a set that two injective maps cover, when the factor of a common point is the
product of the two factors and that of any other point is its one factor. -/
theorem prod_eq_mul_of_cover {M : Type*} [CommMonoid M] {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] {f : α → γ} {g : β → γ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hcover : ∀ c, c ∈ Set.range f ∨ c ∈ Set.range g) (F : α → M) (G : β → M) (H : γ → M)
    (hcommon : ∀ a b, f a = g b → H (f a) = F a * G b)
    (hleft : ∀ a, f a ∉ Set.range g → H (f a) = F a)
    (hright : ∀ b, g b ∉ Set.range f → H (g b) = G b) :
    ∏ c, H c = (∏ a, F a) * ∏ b, G b := by
  rw [Fintype.prod_of_injective f hf F (Function.extend f F 1)
      (fun c hc => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hc ⟨a, ha⟩)
      (fun a => (hf.extend_apply F 1 a).symm),
    Fintype.prod_of_injective g hg G (Function.extend g G 1)
      (fun c hc => Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hc ⟨b, hb⟩)
      (fun b => (hg.extend_apply G 1 b).symm), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases ha : c ∈ Set.range f
  · obtain ⟨a, rfl⟩ := ha
    rw [hf.extend_apply]
    by_cases hb : f a ∈ Set.range g
    · obtain ⟨b, hb⟩ := hb
      rw [hcommon a b hb.symm, ← hb, hg.extend_apply]
    · rw [hleft a hb, Function.extend_apply' _ _ _ fun ⟨b, hb'⟩ => hb ⟨b, hb'⟩, Pi.one_apply,
        mul_one]
  · obtain ⟨b, rfl⟩ := (hcover c).resolve_left ha
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha'⟩ => ha ⟨a, ha'⟩, hg.extend_apply, hright b ha,
      Pi.one_apply, one_mul]

namespace RelativeComplex

variable {m p : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
  {A : PreAbstractSimplicialComplex (Fin p)} (f : Fin p → Fin m) (hf : StrictMono f)
  (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces)

/-- The image of an ordered tetrahedron under an increasing map of vertices. -/
def mapTetrahedron (σ : A.OrdTetrahedron) : L.OrdTetrahedron :=
  ⟨(f σ.1.1, f σ.1.2.1, f σ.1.2.2.1, f σ.1.2.2.2), hf σ.2.1, hf σ.2.2.1, hf σ.2.2.2.1,
    by simpa using hA _ σ.2.2.2.2⟩

theorem mapEdge_injective : Function.Injective (mapEdge f hf hA) := fun _ _ h =>
  Subtype.ext (Prod.ext (hf.injective (congrArg (fun e : L.OrdEdge => e.1.1) h))
    (hf.injective (congrArg (fun e : L.OrdEdge => e.1.2) h)))

theorem mapTriangle_injective : Function.Injective (mapTriangle f hf hA) := fun _ _ h =>
  Subtype.ext (Prod.ext (hf.injective (congrArg (fun e : L.OrdTriangle => e.1.1) h))
    (Prod.ext (hf.injective (congrArg (fun e : L.OrdTriangle => e.1.2.1) h))
      (hf.injective (congrArg (fun e : L.OrdTriangle => e.1.2.2) h))))

theorem mapTetrahedron_injective : Function.Injective (mapTetrahedron f hf hA) := fun _ _ h =>
  Subtype.ext (Prod.ext (hf.injective (congrArg (fun e : L.OrdTetrahedron => e.1.1) h))
    (Prod.ext (hf.injective (congrArg (fun e : L.OrdTetrahedron => e.1.2.1) h))
      (Prod.ext (hf.injective (congrArg (fun e : L.OrdTetrahedron => e.1.2.2.1) h))
        (hf.injective (congrArg (fun e : L.OrdTetrahedron => e.1.2.2.2) h)))))

open Classical in
/-- An ordered edge whose vertices are the image of a simplex is the image of an ordered edge. -/
theorem exists_mapEdge_eq (e : L.OrdEdge) {s : Finset (Fin p)} (hs : s ∈ A.faces)
    (h : s.image f = {e.1.1, e.1.2}) : ∃ a, mapEdge f hf hA a = e := by
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ s, f x = e.1.1 := Finset.mem_image.1 (by rw [h]; simp)
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ s, f y = e.1.2 := Finset.mem_image.1 (by rw [h]; simp)
  exact ⟨⟨(x, y), hf.lt_iff_lt.1 (by rw [hx', hy']; exact e.2.1), mem_faces_of_subset hs
      (Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩) ⟨x, by simp⟩⟩,
    Subtype.ext (Prod.ext hx' hy')⟩

open Classical in
/-- An ordered triangle whose vertices are the image of a simplex is the image of an ordered
triangle. -/
theorem exists_mapTriangle_eq (e : L.OrdTriangle) {s : Finset (Fin p)} (hs : s ∈ A.faces)
    (h : s.image f = {e.1.1, e.1.2.1, e.1.2.2}) : ∃ a, mapTriangle f hf hA a = e := by
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ s, f x = e.1.1 := Finset.mem_image.1 (by rw [h]; simp)
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ s, f y = e.1.2.1 := Finset.mem_image.1 (by rw [h]; simp)
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ s, f z = e.1.2.2 := Finset.mem_image.1 (by rw [h]; simp)
  exact ⟨⟨(x, y, z), hf.lt_iff_lt.1 (by rw [hx', hy']; exact e.2.1),
      hf.lt_iff_lt.1 (by rw [hy', hz']; exact e.2.2.1), mem_faces_of_subset hs
      (Finset.insert_subset_iff.2 ⟨hx, Finset.insert_subset_iff.2
        ⟨hy, Finset.singleton_subset_iff.2 hz⟩⟩) ⟨x, by simp⟩⟩,
    Subtype.ext (Prod.ext hx' (Prod.ext hy' hz'))⟩

open Classical in
/-- An ordered tetrahedron whose vertices are the image of a simplex is the image of an ordered
tetrahedron. -/
theorem exists_mapTetrahedron_eq (e : L.OrdTetrahedron) {s : Finset (Fin p)} (hs : s ∈ A.faces)
    (h : s.image f = {e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2}) :
    ∃ a, mapTetrahedron f hf hA a = e := by
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ s, f x = e.1.1 := Finset.mem_image.1 (by rw [h]; simp)
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ s, f y = e.1.2.1 := Finset.mem_image.1 (by rw [h]; simp)
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ s, f z = e.1.2.2.1 := Finset.mem_image.1 (by rw [h]; simp)
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ s, f w = e.1.2.2.2 := Finset.mem_image.1 (by rw [h]; simp)
  exact ⟨⟨(x, y, z, w), hf.lt_iff_lt.1 (by rw [hx', hy']; exact e.2.1),
      hf.lt_iff_lt.1 (by rw [hy', hz']; exact e.2.2.1),
      hf.lt_iff_lt.1 (by rw [hz', hw']; exact e.2.2.2.1), mem_faces_of_subset hs
      (Finset.insert_subset_iff.2 ⟨hx, Finset.insert_subset_iff.2 ⟨hy, Finset.insert_subset_iff.2
        ⟨hz, Finset.singleton_subset_iff.2 hw⟩⟩⟩) ⟨x, by simp⟩⟩,
    Subtype.ext (Prod.ext hx' (Prod.ext hy' (Prod.ext hz' hw')))⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The restriction of a labelled state along an embedding. -/
def LabelledState.restrict (z : LabelledState k C L) : LabelledState k C A :=
  ⟨z.1 ∘ mapEdge f hf hA, fun t => z.2 (mapTriangle f hf hA t)⟩

/-- An embedding that keeps the orientation of a tetrahedron keeps its weight. -/
theorem tetrahedronWeight_mapTetrahedron {Q : Set (Fin 4 → Fin m)} {R : Set (Fin 4 → Fin p)}
    (z : LabelledState k C L) (σ : A.OrdTetrahedron)
    (hQ : f ∘ σ.toFun ∈ Q ↔ σ.toFun ∈ R) :
    (StateSum.categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (z.1 e)) z.2 (mapTetrahedron f hf hA σ) =
      (StateSum.categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Rᶜ
        (fun e => label k ((LabelledState.restrict f hf hA k z).1 e))
        (LabelledState.restrict f hf hA k z).2 σ := by
  have htoFun : (mapTetrahedron f hf hA σ).toFun = f ∘ σ.toFun := by
    funext i
    fin_cases i <;> rfl
  classical
  unfold StateSum.Model.tetrahedronWeight
  by_cases h : σ.toFun ∈ Rᶜ
  · exact (if_pos (show _ ∈ Qᶜ by rw [htoFun]; exact fun h' => h (hQ.1 h'))).trans
      (Eq.symm ((if_pos h).trans rfl))
  · exact (if_neg (show ¬ _ ∈ Qᶜ by rw [htoFun]; exact fun h' => h fun h'' => h' (hQ.2 h''))).trans
      (Eq.symm ((if_neg h).trans rfl))

end RelativeComplex

end TuraevViro
