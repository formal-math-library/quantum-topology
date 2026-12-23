/-
Relabelling the vertices of a complex in a state sum.
-/
import Canon.Lemmas.StateSum.LabelModel
import Canon.Lemmas.SimplicialComplex.Relabel
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Card

/-!
# Relabelling the vertices in a state sum

The state sum of a system of scalar weights on a complex with linearly ordered vertices is built
from the ordered edges, triangles and tetrahedra of the complex.  This file shows that it does
not change when the vertices are renamed by a map `f` that is strictly monotone on them; the
renamings that change the orders of the simplices are in `Canon.Lemmas.StateSum.LocalOrder`.

## Main results

* `StateSum.combSum_map_of_strictMonoOn`: if `f` is strictly monotone on the vertices, the
  ordered simplices of `K.map f` are the images of those of `K` and the state sum is unchanged.
* `PreAbstractSimplicialComplex.ncard_vertices_map`, `flip_map`, `Flippable.map`: vertices,
  flips and their side conditions under a renaming (`vertices_map` and `map_map` are in
  `Canon.Lemmas.SimplicialComplex.Link`).
-/

namespace PreAbstractSimplicialComplex

section Transport

variable {V W U : Type*} [DecidableEq W] [DecidableEq U] {K : PreAbstractSimplicialComplex V}

/-- A renaming that is injective on the vertices keeps their number. -/
theorem ncard_vertices_map {f : V → W} (hf : Set.InjOn f K.vertices) :
    (K.map f).vertices.ncard = K.vertices.ncard := by
  rw [vertices_map, hf.ncard_image]

variable [DecidableEq V]

/-- A flip commutes with a renaming that is injective on the vertices of the complex and of the
two simplices of the flip. -/
theorem flip_map {f : V → W} {s t : Finset V}
    (hf : Set.InjOn f (K.vertices ∪ (s : Set V) ∪ (t : Set V))) :
    (K.flip s t).map f = (K.map f).flip (s.image f) (t.image f) := by
  have hs : (s : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) :=
    fun x hx => Or.inl (Or.inr hx)
  ext g'
  change g' ∈ ((K.flip s t).map f).faces ↔ g' ∈ (K.map f).flip (s.image f) (t.image f)
  rw [mem_faces_map, mem_flip]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hsg, hg2⟩ := mem_flip.1 hg
    have hgA : (g : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) := by
      rcases hg2 with h | h
      · exact fun x hx => Or.inl (Or.inl (subset_vertices_of_mem h hx))
      · intro x hx
        rcases Finset.mem_union.1 (h.2 (Finset.mem_coe.1 hx)) with h' | h'
        · exact Or.inl (Or.inr (Finset.mem_coe.2 h'))
        · exact Or.inr (Finset.mem_coe.2 h')
    refine ⟨fun h => hsg (subset_of_image_subset_image hf hs hgA h), ?_⟩
    rcases hg2 with h | h
    · exact Or.inl (mem_faces_map.2 ⟨g, h, rfl⟩)
    · refine Or.inr ⟨h.1.image f, ?_⟩
      rw [← Finset.image_union]
      exact Finset.image_subset_image h.2
  · rintro ⟨hsg, h | h⟩
    · obtain ⟨g, hg, rfl⟩ := mem_faces_map.1 h
      exact ⟨g, mem_flip.2 ⟨fun h' => hsg (Finset.image_subset_image h'), Or.inl hg⟩, rfl⟩
    · rw [← Finset.image_union] at h
      obtain ⟨g, hg, rfl⟩ := Finset.subset_image_iff.1 h.2
      exact ⟨g, mem_flip.2 ⟨fun h' => hsg (Finset.image_subset_image h'),
        Or.inr ⟨Finset.image_nonempty.1 h.1, hg⟩⟩, rfl⟩

/-- The side conditions of a flip are kept by a renaming that is injective on the vertices of
the complex and of the two simplices of the flip. -/
theorem Flippable.map {f : V → W} {s t : Finset V} (h : K.Flippable s t)
    (hf : Set.InjOn f (K.vertices ∪ (s : Set V) ∪ (t : Set V))) :
    (K.map f).Flippable (s.image f) (t.image f) := by
  have hK : ∀ g ∈ K.faces, (g : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) :=
    fun g hg x hx => Or.inl (Or.inl (subset_vertices_of_mem hg hx))
  have hs : (s : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) :=
    fun x hx => Or.inl (Or.inr hx)
  have ht : (t : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) :=
    fun x hx => Or.inr hx
  have hdisj : ∀ {a b : Finset V}, (a : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) →
      (b : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) →
      (Disjoint (a.image f) (b.image f) ↔ Disjoint a b) := by
    intro a b ha hb
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h' x hxa hxb
      exact h' (Finset.mem_image_of_mem f hxa) (Finset.mem_image_of_mem f hxb)
    · intro h' y hya hyb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hya
      obtain ⟨x', hx', hxx⟩ := Finset.mem_image.1 hyb
      have : x' = x := hf (hb (Finset.mem_coe.2 hx')) (ha (Finset.mem_coe.2 hx)) hxx
      exact h' hx (this ▸ hx')
  have heq : ∀ {a b : Finset V}, (a : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) →
      (b : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) → a.image f = b.image f → a = b :=
    fun ha hb e => Finset.Subset.antisymm (subset_of_image_subset_image hf ha hb e.subset)
      (subset_of_image_subset_image hf hb ha e.symm.subset)
  refine ⟨mem_faces_map.2 ⟨s, h.mem, rfl⟩, ?_, h.nonempty.image f, (hdisj hs ht).2 h.disjoint,
    ?_⟩
  · intro h'
    obtain ⟨g, hg, e⟩ := mem_faces_map.1 h'
    exact h.not_mem (heq (hK g hg) ht e ▸ hg)
  · intro g' hg'
    constructor
    · rintro ⟨hd, hm⟩
      obtain ⟨u, hu, e⟩ := mem_faces_map.1 hm
      have hsub : g' ⊆ u.image f := by
        rw [e]
        exact Finset.subset_union_left
      obtain ⟨g, hgu, rfl⟩ := Finset.subset_image_iff.1 hsub
      have hgA : (g : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) :=
        fun x hx => hK u hu (hgu hx)
      have hgsA : ((g ∪ s : Finset V) : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) := by
        intro x hx
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h1 | h1
        · exact hgA (Finset.mem_coe.2 h1)
        · exact hs (Finset.mem_coe.2 h1)
      rw [← Finset.image_union] at e
      have hgs : g ∪ s = u := (heq (hK u hu) hgsA e).symm
      have hlink := (h.link_iff g (Finset.image_nonempty.1 hg')).1
        ⟨(hdisj hgA hs).1 hd, hgs ▸ hu⟩
      exact ⟨Finset.image_subset_image hlink.1,
        fun h2 => hlink.2 (subset_of_image_subset_image hf ht hgA h2)⟩
    · intro hlt
      obtain ⟨g, hgt, rfl⟩ := Finset.subset_image_iff.1 hlt.1
      have hgA : (g : Set V) ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) :=
        fun x hx => ht (hgt hx)
      have hlink := (h.link_iff g (Finset.image_nonempty.1 hg')).2
        ⟨hgt, fun h2 => hlt.2 (Finset.image_subset_image h2)⟩
      refine ⟨(hdisj hgA hs).2 hlink.1, ?_⟩
      rw [← Finset.image_union]
      exact mem_faces_map.2 ⟨_, hlink.2, rfl⟩

end Transport

end PreAbstractSimplicialComplex

open PreAbstractSimplicialComplex

namespace StateSum

section Mono

variable {V W : Type*} [LinearOrder V] [LinearOrder W] {K : PreAbstractSimplicialComplex V}

/-- The image of an ordered edge under a map that is strictly monotone on the vertices. -/
def mapOrdEdge (f : V → W) (hf : StrictMonoOn f K.vertices) (e : K.OrdEdge) :
    (K.map f).OrdEdge :=
  ⟨(f e.1.1, f e.1.2),
    hf (subset_vertices_of_mem e.2.2 (by simp)) (subset_vertices_of_mem e.2.2 (by simp)) e.2.1,
    mem_faces_map.2 ⟨_, e.2.2, by rw [Finset.image_insert, Finset.image_singleton]⟩⟩

/-- The image of an ordered triangle under a map that is strictly monotone on the vertices. -/
def mapOrdTriangle (f : V → W) (hf : StrictMonoOn f K.vertices) (t : K.OrdTriangle) :
    (K.map f).OrdTriangle :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2),
    hf (subset_vertices_of_mem t.2.2.2 (by simp)) (subset_vertices_of_mem t.2.2.2 (by simp))
      t.2.1,
    hf (subset_vertices_of_mem t.2.2.2 (by simp)) (subset_vertices_of_mem t.2.2.2 (by simp))
      t.2.2.1,
    mem_faces_map.2 ⟨_, t.2.2.2, by
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]⟩⟩

/-- The image of an ordered tetrahedron under a map that is strictly monotone on the
vertices. -/
def mapOrdTetrahedron (f : V → W) (hf : StrictMonoOn f K.vertices) (σ : K.OrdTetrahedron) :
    (K.map f).OrdTetrahedron :=
  ⟨(f σ.1.1, f σ.1.2.1, f σ.1.2.2.1, f σ.1.2.2.2),
    hf (subset_vertices_of_mem σ.2.2.2.2 (by simp)) (subset_vertices_of_mem σ.2.2.2.2 (by simp))
      σ.2.1,
    hf (subset_vertices_of_mem σ.2.2.2.2 (by simp)) (subset_vertices_of_mem σ.2.2.2.2 (by simp))
      σ.2.2.1,
    hf (subset_vertices_of_mem σ.2.2.2.2 (by simp)) (subset_vertices_of_mem σ.2.2.2.2 (by simp))
      σ.2.2.2.1,
    mem_faces_map.2 ⟨_, σ.2.2.2.2, by
      rw [Finset.image_insert, Finset.image_insert, Finset.image_insert,
        Finset.image_singleton]⟩⟩

variable (f : V → W) (hf : StrictMonoOn f K.vertices)

/-- The ordering of the image of an ordered tetrahedron is the image of its ordering. -/
theorem mapOrdTetrahedron_toFun (σ : K.OrdTetrahedron) :
    (mapOrdTetrahedron f hf σ).toFun = f ∘ σ.toFun := by
  funext i
  fin_cases i <;> rfl

include hf in
/-- The map of ordered edges induced by a map that is strictly monotone on the vertices is a
bijection. -/
theorem mapOrdEdge_bijective : Function.Bijective (mapOrdEdge f hf) := by
  constructor
  · intro e e' h
    have h1 : f e.1.1 = f e'.1.1 := congrArg (fun x => x.1.1) h
    have h2 : f e.1.2 = f e'.1.2 := congrArg (fun x => x.1.2) h
    exact Subtype.ext (Prod.ext
      (hf.injOn (subset_vertices_of_mem e.2.2 (by simp))
        (subset_vertices_of_mem e'.2.2 (by simp)) h1)
      (hf.injOn (subset_vertices_of_mem e.2.2 (by simp))
        (subset_vertices_of_mem e'.2.2 (by simp)) h2))
  · rintro ⟨⟨a, b⟩, hab, hface⟩
    obtain ⟨s, hs, hsf⟩ := mem_faces_map.1 hface
    have ha : a ∈ s.image f := by rw [hsf]; simp
    have hb : b ∈ s.image f := by rw [hsf]; simp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    have hxv := subset_vertices_of_mem hs (Finset.mem_coe.2 hx)
    have hyv := subset_vertices_of_mem hs (Finset.mem_coe.2 hy)
    refine ⟨⟨(x, y), (hf.lt_iff_lt hxv hyv).1 hab, mem_faces_of_subset hs ?_ ⟨x, by simp⟩⟩, rfl⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

include hf in
/-- The map of ordered triangles induced by a map that is strictly monotone on the vertices is
a bijection. -/
theorem mapOrdTriangle_bijective : Function.Bijective (mapOrdTriangle f hf) := by
  constructor
  · intro t t' h
    have h1 : f t.1.1 = f t'.1.1 := congrArg (fun x => x.1.1) h
    have h2 : f t.1.2.1 = f t'.1.2.1 := congrArg (fun x => x.1.2.1) h
    have h3 : f t.1.2.2 = f t'.1.2.2 := congrArg (fun x => x.1.2.2) h
    exact Subtype.ext (Prod.ext
      (hf.injOn (subset_vertices_of_mem t.2.2.2 (by simp))
        (subset_vertices_of_mem t'.2.2.2 (by simp)) h1)
      (Prod.ext (hf.injOn (subset_vertices_of_mem t.2.2.2 (by simp))
        (subset_vertices_of_mem t'.2.2.2 (by simp)) h2)
      (hf.injOn (subset_vertices_of_mem t.2.2.2 (by simp))
        (subset_vertices_of_mem t'.2.2.2 (by simp)) h3)))
  · rintro ⟨⟨a, b, c⟩, hab, hbc, hface⟩
    obtain ⟨s, hs, hsf⟩ := mem_faces_map.1 hface
    have ha : a ∈ s.image f := by rw [hsf]; simp
    have hb : b ∈ s.image f := by rw [hsf]; simp
    have hc : c ∈ s.image f := by rw [hsf]; simp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
    have hxv := subset_vertices_of_mem hs (Finset.mem_coe.2 hx)
    have hyv := subset_vertices_of_mem hs (Finset.mem_coe.2 hy)
    have hzv := subset_vertices_of_mem hs (Finset.mem_coe.2 hz)
    refine ⟨⟨(x, y, z), (hf.lt_iff_lt hxv hyv).1 hab, (hf.lt_iff_lt hyv hzv).1 hbc,
      mem_faces_of_subset hs ?_ ⟨x, by simp⟩⟩, rfl⟩
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption

include hf in
/-- The map of ordered tetrahedra induced by a map that is strictly monotone on the vertices is
a bijection. -/
theorem mapOrdTetrahedron_bijective : Function.Bijective (mapOrdTetrahedron f hf) := by
  constructor
  · intro σ σ' h
    have h1 : f σ.1.1 = f σ'.1.1 := congrArg (fun x => x.1.1) h
    have h2 : f σ.1.2.1 = f σ'.1.2.1 := congrArg (fun x => x.1.2.1) h
    have h3 : f σ.1.2.2.1 = f σ'.1.2.2.1 := congrArg (fun x => x.1.2.2.1) h
    have h4 : f σ.1.2.2.2 = f σ'.1.2.2.2 := congrArg (fun x => x.1.2.2.2) h
    exact Subtype.ext (Prod.ext
      (hf.injOn (subset_vertices_of_mem σ.2.2.2.2 (by simp))
        (subset_vertices_of_mem σ'.2.2.2.2 (by simp)) h1)
      (Prod.ext (hf.injOn (subset_vertices_of_mem σ.2.2.2.2 (by simp))
        (subset_vertices_of_mem σ'.2.2.2.2 (by simp)) h2)
      (Prod.ext (hf.injOn (subset_vertices_of_mem σ.2.2.2.2 (by simp))
        (subset_vertices_of_mem σ'.2.2.2.2 (by simp)) h3)
      (hf.injOn (subset_vertices_of_mem σ.2.2.2.2 (by simp))
        (subset_vertices_of_mem σ'.2.2.2.2 (by simp)) h4))))
  · rintro ⟨⟨a, b, c, e⟩, hab, hbc, hce, hface⟩
    obtain ⟨s, hs, hsf⟩ := mem_faces_map.1 hface
    have ha : a ∈ s.image f := by rw [hsf]; simp
    have hb : b ∈ s.image f := by rw [hsf]; simp
    have hc : c ∈ s.image f := by rw [hsf]; simp
    have he : e ∈ s.image f := by rw [hsf]; simp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
    have hxv := subset_vertices_of_mem hs (Finset.mem_coe.2 hx)
    have hyv := subset_vertices_of_mem hs (Finset.mem_coe.2 hy)
    have hzv := subset_vertices_of_mem hs (Finset.mem_coe.2 hz)
    have htv := subset_vertices_of_mem hs (Finset.mem_coe.2 ht)
    refine ⟨⟨(x, y, z, t), (hf.lt_iff_lt hxv hyv).1 hab, (hf.lt_iff_lt hyv hzv).1 hbc,
      (hf.lt_iff_lt hzv htv).1 hce, mem_faces_of_subset hs ?_ ⟨x, by simp⟩⟩, rfl⟩
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption

variable {k : Type*} [Field k] {J I₀ : Type*}

omit [Field k] in
/-- The scalar weight of the image of an ordered tetrahedron under a map that is strictly
monotone on the vertices is the weight of the tetrahedron for the labelling and the state
pulled back. -/
theorem tetScalar_mapOrdTetrahedron (gp gn : TetWeights k J I₀) {P : Set (Fin 4 → V)}
    (hP : ∀ v ∈ P, ∀ i, v i ∈ K.vertices) (ℓ : (K.map f).OrdEdge → J)
    (s : (K.map f).OrdTriangle → I₀) (σ : K.OrdTetrahedron) :
    tetScalar gp gn ((fun v => f ∘ v) '' P) ℓ s (mapOrdTetrahedron f hf σ) =
      tetScalar gp gn P (ℓ ∘ mapOrdEdge f hf) (s ∘ mapOrdTriangle f hf) σ := by
  have hσ : ∀ i, σ.toFun i ∈ K.vertices := by
    intro i
    apply subset_vertices_of_mem σ.2.2.2.2
    fin_cases i <;> simp [OrdTetrahedron.toFun]
  have hmem : (mapOrdTetrahedron f hf σ).toFun ∈ (fun v => f ∘ v) '' P ↔ σ.toFun ∈ P := by
    rw [mapOrdTetrahedron_toFun]
    constructor
    · rintro ⟨v, hv, e⟩
      have : v = σ.toFun := funext fun i => hf.injOn (hP v hv i) (hσ i) (congrFun e i)
      exact this ▸ hv
    · exact fun h => ⟨_, h, rfl⟩
  by_cases h : σ.toFun ∈ P
  · rw [tetScalar, tetScalar, if_pos h, if_pos (hmem.2 h)]
    rfl
  · rw [tetScalar, tetScalar, if_neg h, if_neg (fun h' => h (hmem.1 h'))]
    rfl

include hf in
/-- **Relabelling by an order-preserving map.**  The state sum of a system of scalar weights
does not change when the vertices of the complex are renamed by a map that is strictly monotone
on them. -/
theorem combSum_map_of_strictMonoOn (d : J → k) (gp gn : TetWeights k J I₀)
    {P : Set (Fin 4 → V)} (hP : ∀ v ∈ P, ∀ i, v i ∈ K.vertices) :
    combSum d gp gn (K.map f) ((fun v => f ∘ v) '' P) = combSum d gp gn K P := by
  unfold combSum
  let eE := Equiv.ofBijective _ (mapOrdEdge_bijective f hf)
  let eT := Equiv.ofBijective _ (mapOrdTriangle_bijective f hf)
  let eΘ := Equiv.ofBijective _ (mapOrdTetrahedron_bijective f hf)
  rw [← finsum_comp_equiv (Equiv.arrowCongr eE (Equiv.refl J))]
  refine finsum_congr fun ℓ => ?_
  have hℓ : (Equiv.arrowCongr eE (Equiv.refl J) ℓ) ∘ mapOrdEdge f hf = ℓ := by
    funext e
    change ℓ (eE.symm (eE e)) = ℓ e
    rw [Equiv.symm_apply_apply]
  congr 1
  · rw [← finsum_comp_equiv (Equiv.arrowCongr eT (Equiv.refl I₀))]
    refine finsum_congr fun s => ?_
    have hs : (Equiv.arrowCongr eT (Equiv.refl I₀) s) ∘ mapOrdTriangle f hf = s := by
      funext t
      change s (eT.symm (eT t)) = s t
      rw [Equiv.symm_apply_apply]
    rw [← finprod_comp_equiv eΘ]
    refine finprod_congr fun σ => ?_
    change tetScalar gp gn _ _ _ (mapOrdTetrahedron f hf σ) = _
    rw [tetScalar_mapOrdTetrahedron f hf gp gn hP, hℓ, hs]
  · rw [← finprod_comp_equiv eE]
    refine finprod_congr fun e => ?_
    change d (ℓ (eE.symm (eE e))) = d (ℓ e)
    rw [Equiv.symm_apply_apply]

end Mono

end StateSum
