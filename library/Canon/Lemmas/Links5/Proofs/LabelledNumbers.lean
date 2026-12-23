/-
Numbers of normal discs on labelled tetrahedra and Haken's normal cone.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.NormalSurface.Triangulation
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatFlags
import Canon.NormalSurface.Cone
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EdgeStar

/-!
# Labelled numbers and the matching equations

`NormalSurfaces.Retriangulate.IsLabelledNumbers V x` asks of numbers `x` of normal discs, on
tetrahedra with the corner labels `V`, that an edge have as many points in all the tetrahedra at
it.  `NormalSurface.hakenCone K` is the cone of the solutions of the matching equations, which
compare the arcs in a common triangle of two tetrahedra.

The points on the sides of a triangle determine its arcs and the other way round.  So labelled
numbers solve the matching equations.  The converse needs that the tetrahedra at an edge are joined
through triangles at it, which holds in a triangulated three-manifold.

## Main results

* `Links5.isMatching_of_isLabelledNumbers`: labelled numbers solve the matching equations.
* `Links5.isLabelledNumbers_iff_mem_hakenCone`: in a triangulated three-manifold they are the
  integral points of Haken's cone with at most one type of square in a tetrahedron.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing
open LowDimensionalTopology.Tower

namespace Links5

section Arcs

variable {N : ℕ} {v : Fin 4 → Fin N}

/-- The marked side of a type of disc in a tetrahedron with increasing labels. -/
theorem discCut_image (hv : StrictMono v) (k : Fin 7) :
    discCut (Finset.univ.image v) k =
      (Finset.univ.filter fun b : Fin 4 => b.val ∈ cutRanks k).image v := by
  have hrank : ∀ b, ((Finset.univ.image v).filter fun w => w < v b).card = b.val := fun b => by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hv.injective]
    simp [hv.lt_iff_lt, Finset.filter_gt_eq_Iio]
  ext u
  simp only [discCut, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨b, rfl⟩, hb⟩
    exact ⟨b, hrank b ▸ hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, rfl⟩, (hrank b).symm ▸ hb⟩

/-- A disc has an arc about a corner of a triangle exactly when it separates the corner from the
other two. -/
theorem discCut_separates_iff (hv : StrictMono v) (k : Fin 7) {a b : Fin 4} (hab : a ≠ b) :
    (discCut (Finset.univ.image v) k ∩ (Finset.univ.erase a).image v = {v b} ∨
      (Finset.univ.erase a).image v \ discCut (Finset.univ.image v) k = {v b}) ↔
        arcNumber (k.castLE (by norm_num)) a b = 1 := by
  have key : ∀ (k : Fin 7) (a b : Fin 4), a ≠ b →
      (((Finset.univ.filter fun b : Fin 4 => b.val ∈ cutRanks k) ∩ Finset.univ.erase a = {b} ∨
        Finset.univ.erase a \ (Finset.univ.filter fun b : Fin 4 => b.val ∈ cutRanks k) = {b}) ↔
          arcNumber (k.castLE (by norm_num)) a b = 1) := by
    decide
  rw [← key k a b hab, discCut_image hv, ← Finset.image_inter _ _ hv.injective,
    ← Finset.image_sdiff _ _ hv.injective, ← Finset.image_singleton,
    (Finset.image_injective hv.injective).eq_iff, (Finset.image_injective hv.injective).eq_iff]

end Arcs

variable {N : ℕ} {τ : Type} {K : AbstractSimplicialComplex (Fin N)} {V : τ → Fin 4 → Fin N}
  {x : τ × Fin 10 → ℕ}

/-- The numbers of triangles and squares as a vector on the tetrahedra of the complex. -/
def normalVector (e : τ ≃ {s // s ∈ K ∧ s.card = 4}) (x : τ × Fin 10 → ℕ) :
    {s // s ∈ K ∧ s.card = 4} × Fin 7 → ℕ :=
  fun i => x (e.symm i.1, i.2.castLE (by norm_num))

section Vector

variable (hV : ∀ t, StrictMono (V t)) {e : τ ≃ {s // s ∈ K ∧ s.card = 4}}
  (he : ∀ t, (e t : Finset (Fin N)) = Finset.univ.image (V t))
include hV he

/-- The arcs of the vector are the arcs of the numbers. -/
theorem arcCount_normalVector (hoct : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0) (t : τ)
    {a b : Fin 4} (hab : a ≠ b) :
    arcCount K (normalVector e x) (e t) ((Finset.univ.erase a).image (V t)) (V t b) =
      arcSum x (t, a) b := by
  have hsum : ∀ f : Fin 10 → ℕ, (∀ k : Fin 10, 7 ≤ k.val → f k = 0) →
      ∑ k, f k = ∑ k : Fin 7, f (k.castLE (by norm_num)) := fun f hf => by
    have h := Fin.sum_univ_add (a := 7) (b := 3) f
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin 3))) fun k _ =>
      hf (k.natAdd 7) (Nat.le_add_right 7 k), add_zero] at h
    exact h
  rw [arcSum, hsum _ fun k hk => by rw [hoct t k hk, mul_zero], arcCount]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := arcNumber_le_one (k.castLE (by norm_num)) a b
  simp only [he t, discCut_separates_iff (hV t) k hab, normalVector, Equiv.symm_apply_apply]
  split_ifs with h
  · rw [h, one_mul]
  · rw [show arcNumber (k.castLE (by norm_num)) a b = 0 by omega, zero_mul]

/-- The vector solves the matching equations exactly when common triangles have the same arcs. -/
theorem isMatching_normalVector_iff (hoct : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0) :
    IsMatching K (normalVector e x) ↔ ∀ t u a a', (Finset.univ.erase a).image (V t) =
      (Finset.univ.erase a').image (V u) → ∀ b b', b ≠ a → V t b = V u b' →
        arcSum x (t, a) b = arcSum x (u, a') b' := by
  have hface : ∀ t (F : Finset (Fin N)), F.card = 3 → F ⊆ (e t : Finset (Fin N)) →
      ∃ a, F = (Finset.univ.erase a).image (V t) := fun t F hF hsub => by
    rw [he t] at hsub
    obtain ⟨A, -, rfl⟩ := Finset.subset_image_iff.1 hsub
    rw [Finset.card_image_of_injective _ (hV t).injective] at hF
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show Aᶜ.card = 1 by
      rw [Finset.card_compl, Fintype.card_fin, hF])
    exact ⟨a, by rw [← compl_compl A, ha, Finset.compl_singleton]⟩
  constructor
  · intro h t u a a' hF b b' hb hbb
    have hb' : b' ≠ a' := by
      have := hF ▸ Finset.mem_image_of_mem (V t) (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
      obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 this
      exact (hV u).injective (hcb.trans hbb) ▸ (Finset.mem_erase.1 hc).1
    have := h (e t) (e u) ((Finset.univ.erase a).image (V t))
      (by rw [Finset.card_image_of_injective _ (hV t).injective]; simp)
      (by rw [he t]; exact Finset.image_subset_image (Finset.erase_subset _ _))
      (by rw [hF, he u]; exact Finset.image_subset_image (Finset.erase_subset _ _)) (V t b)
      (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩))
    rwa [arcCount_normalVector hV he hoct t hb.symm, hF, hbb,
      arcCount_normalVector hV he hoct u hb'.symm] at this
  · intro h s s' F hF hs hs' w hw
    obtain ⟨t, rfl⟩ := e.surjective s
    obtain ⟨u, rfl⟩ := e.surjective s'
    obtain ⟨a, rfl⟩ := hface t F hF hs
    obtain ⟨a', hF'⟩ := hface u _ hF hs'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨b', hb', hbb⟩ := Finset.mem_image.1 (hF' ▸ hw)
    rw [arcCount_normalVector hV he hoct t (Finset.mem_erase.1 hb).1.symm, hF', ← hbb,
      arcCount_normalVector hV he hoct u (Finset.mem_erase.1 hb').1.symm]
    exact h t u a a' hF' b b' (Finset.mem_erase.1 hb).1 hbb.symm

omit he in
/-- A triangle whose corners are corners of another tetrahedron is a triangle of it. -/
theorem exists_face_eq {t u : τ} {a : Fin 4} (h : ∀ d, d ≠ a → V t d ∈ range (V u)) :
    ∃ a', (Finset.univ.erase a).image (V t) = (Finset.univ.erase a').image (V u) := by
  obtain ⟨A, -, hA⟩ := Finset.subset_image_iff.1 (show (Finset.univ.erase a).image (V t) ⊆
    Finset.univ.image (V u) from fun w hw => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨d', hd'⟩ := h d (Finset.mem_erase.1 hd).1
      exact Finset.mem_image.2 ⟨d', Finset.mem_univ _, hd'⟩)
  have hcard := congrArg Finset.card hA
  rw [Finset.card_image_of_injective _ (hV t).injective,
    Finset.card_image_of_injective _ (hV u).injective] at hcard
  obtain ⟨a', ha'⟩ := Finset.card_eq_one.1 (show Aᶜ.card = 1 by
    rw [Finset.card_compl, Fintype.card_fin, hcard]; simp)
  exact ⟨a', by rw [← hA, ← compl_compl A, ha', Finset.compl_singleton]⟩

/-- **Labelled numbers solve the matching equations**, in any complex. -/
theorem isMatching_of_isLabelledNumbers (h : IsLabelledNumbers V x) :
    IsMatching K (normalVector e x) := by
  rw [isMatching_normalVector_iff hV he h.numbers.octagon]
  intro t u a a' hF b b' hb hbb
  have hcorner : ∀ c, c ≠ a → ∃ c', c' ≠ a' ∧ V t c = V u c' := fun c hc => by
    have := hF ▸ Finset.mem_image_of_mem (V t) (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)
    obtain ⟨c', hc', e⟩ := Finset.mem_image.1 this
    exact ⟨c', (Finset.mem_erase.1 hc').1, e.symm⟩
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ : ∃ c d, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ c ≠ d :=
    (by decide : ∀ a b : Fin 4, b ≠ a → ∃ c d, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ c ≠ d) a b hb
  obtain ⟨b'', hb'', hbb''⟩ := hcorner b hb
  obtain rfl := (hV u).injective (hbb.symm.trans hbb'')
  obtain ⟨c', hc', hcc⟩ := hcorner c hca
  obtain ⟨d', hd', hdd⟩ := hcorner d hda
  have hne : ∀ {i j i' j'}, i ≠ j → V t i = V u i' → V t j = V u j' → i' ≠ j' :=
    fun hij hi hj e => hij ((hV t).injective (hi.trans (e ▸ hj.symm)))
  have h₁ := h.edgeGaps_eq t u b c b' c' hbb hcc
  have h₂ := h.edgeGaps_eq t u b d b' d' hbb hdd
  have h₃ := h.edgeGaps_eq t u c d c' d' hcc hdd
  rw [edgeGaps_eq_arcSum hcb.symm hb.symm hca.symm,
    edgeGaps_eq_arcSum (hne hcb.symm hbb hcc) hb''.symm hc'.symm] at h₁
  rw [edgeGaps_eq_arcSum hdb.symm hb.symm hda.symm,
    edgeGaps_eq_arcSum (hne hdb.symm hbb hdd) hb''.symm hd'.symm] at h₂
  rw [edgeGaps_eq_arcSum hcd hca.symm hda.symm,
    edgeGaps_eq_arcSum (hne hcd hcc hdd) hc'.symm hd'.symm] at h₃
  omega

/-- **The two notions agree** where the tetrahedra at an edge are joined through triangles at it:
labelled numbers are the solutions of the matching equations without octagon and with one type of
square in a tetrahedron. -/
theorem isLabelledNumbers_iff_isMatching (hlink : IsEdgeLinked V) :
    IsLabelledNumbers V x ↔ IsDiscNumbers x ∧ IsMatching K (normalVector e x) := by
  refine ⟨fun h => ⟨h.numbers, isMatching_of_isLabelledNumbers hV he h⟩, fun ⟨hx, h⟩ =>
    ⟨hx, fun t => (hV t).injective, fun t u htu => e.injective (Subtype.ext ?_),
      fun t u b c b' c' hb hc => ?_⟩⟩
  · rw [he, he]
    exact Finset.coe_injective (by simpa using htu)
  rw [isMatching_normalVector_iff hV he hx.octagon] at h
  rcases eq_or_ne b c with rfl | hbc
  · obtain rfl := (hV u).injective (hb.symm.trans hc)
    rw [edgeGaps_self, edgeGaps_self]
  suffices H : ∀ w, Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧
      V w i = V t b ∧ V w j = V t c ∧ w ≠ w' ∧ ∀ d, d ≠ a → V w d ∈ range (V w')) t w →
      ∀ b' c', V t b = V w b' → V t c = V w c' → edgeGaps x t b c = edgeGaps x w b' c' from
    H u (hlink t u b c b' c' hbc hb hc) b' c' hb hc
  intro w hw
  induction hw with
  | refl =>
    intro b' c' hb hc
    rw [(hV t).injective hb, (hV t).injective hc]
  | @tail w w' _ hstep ih =>
    intro b' c' hb hc
    obtain ⟨a, i, j, hij, hia, hja, hi, hj, -, hsub⟩ := hstep
    obtain ⟨a', hF⟩ := exists_face_eq hV hsub
    have hcorner : ∀ {c c'}, c ≠ a → V w c = V w' c' → c' ≠ a' := fun {c c'} hc e => by
      have := hF ▸ Finset.mem_image_of_mem (V w) (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)
      obtain ⟨c'', hc'', e'⟩ := Finset.mem_image.1 this
      exact (hV w').injective (e'.trans e) ▸ (Finset.mem_erase.1 hc'').1
    have hib := hi.trans hb
    have hjc := hj.trans hc
    rw [ih i j hi.symm hj.symm, edgeGaps_eq_arcSum hij hia.symm hja.symm, edgeGaps_eq_arcSum
      (fun e => hij ((hV w).injective (hib.trans ((congrArg _ e).trans hjc.symm)))) (hcorner hia hib).symm
        (hcorner hja hjc).symm, h w w' a a' hF i b' hia hib, h w w' a a' hF j c' hja hjc]

end Vector

/-- The vector is in Haken's cone exactly when it solves the matching equations. -/
theorem mem_hakenCone_iff (z : {s // s ∈ K ∧ s.card = 4} × Fin 7 → ℕ) :
    (fun i => (z i : ℝ)) ∈ hakenCone K ↔ IsMatching K z := by
  have h : ∀ s F u, arcCount K (fun i => (z i : ℝ)) s F u = (arcCount K z s F u : ℕ) :=
    fun s F u => by simp [arcCount, Nat.cast_sum, Nat.cast_ite]
  refine ⟨fun hz s s' F hF hs hs' u hu => ?_, fun hz => ⟨fun i => Nat.cast_nonneg _,
    fun s s' F hF hs hs' u hu => ?_⟩⟩
  · have := hz.2 s s' F hF hs hs' u hu
    rw [h, h] at this
    exact_mod_cast this
  · rw [h, h, hz s s' F hF hs hs' u hu]

section Manifold

variable {X : Type*} [TopologicalSpace X] (hX : TopManifold.IsTopologicalManifold 3 X)
  (T : TriangulationB X) {W : τ → Fin 4 → Fin T.numVertices} (hW : ∀ t, StrictMono (W t))
  {e : τ ≃ {s // s ∈ T.complex ∧ s.card = 4}}
  (he : ∀ t, (e t : Finset (Fin T.numVertices)) = Finset.univ.image (W t))
include hX hW he

/-- In a triangulated three-manifold the tetrahedra at an edge are joined through triangles. -/
theorem isEdgeLinked_of_triangulation : IsEdgeLinked W := by
  classical
  intro t u b c b' c' hbc hb hc
  let U := T.toOther (Homeomorph.refl X)
  have hK := U.finite_faces_geometricComplex
  let f : τ → Finset (Fin T.numVertices → ℝ) := fun w =>
    (Finset.univ.image (W w)).map Canon.unitVertex
  have hf : Injective f := fun w w' h => e.injective (Subtype.ext (by
    rw [he, he, Finset.map_injective _ h]))
  have htop : ∀ q, q ∈ Canon.topFaces hK 3 ↔ ∃ w, f w = q := fun q => by
    rw [Canon.mem_topFaces]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, h4⟩
      obtain ⟨w, hw⟩ := e.surjective ⟨s, hs, by simpa using h4⟩
      exact ⟨w, congrArg (Finset.map _) ((he w).symm.trans (congrArg Subtype.val hw))⟩
    · rintro ⟨w, rfl⟩
      refine ⟨⟨_, he w ▸ (e w).2.1, rfl⟩, ?_⟩
      rw [Finset.card_map, ← he w, (e w).2.2]
  have hpair : ∀ w i j, W t b = W w i → W t c = W w j →
      ({Canon.unitVertex (W t b), Canon.unitVertex (W t c)} : Finset (Fin T.numVertices → ℝ)) ⊆
        f w := fun w i j hi hj => by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, f, Finset.mem_map', hi, hj,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), and_self]
  have hwalk := Canon.reflTransGen_adjAround_edge hK
    (hX.toOther.of_homeomorph U.spaceHomeo.symm)
    (Canon.unitVertex.injective.ne ((hW t).injective.ne hbc))
    (U.geometricComplex.down_closed ((Canon.mem_topFaces hK).1 ((htop _).2 ⟨t, rfl⟩)).1
      (hpair t b c rfl rfl) (Finset.insert_nonempty _ _))
    ((htop _).2 ⟨t, rfl⟩) (hpair t b c rfl rfl) ((htop _).2 ⟨u, rfl⟩) (hpair u b' c' hb hc)
  suffices H : ∀ p, Relation.ReflTransGen (Canon.AdjAround U.geometricComplex 3
      {Canon.unitVertex (W t b), Canon.unitVertex (W t c)}) (f t) p → ∀ w, f w = p →
      Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ W w i = W t b ∧
        W w j = W t c ∧ w ≠ w' ∧ ∀ d, d ≠ a → W w d ∈ range (W w')) t w from H _ hwalk u rfl
  intro p hp
  induction hp with
  | refl =>
    intro w hw
    rw [hf hw]
  | @tail p q _ hpq ih =>
    obtain ⟨⟨hpK, hpe, hpc⟩, ⟨-, hqe, -⟩, hcard⟩ := hpq
    obtain ⟨w, rfl⟩ := (htop _).1 ((Canon.mem_topFaces hK).2 ⟨hpK, hpc⟩)
    rintro w' rfl
    -- the corner of `w` that is no corner of `w'`
    rw [← Finset.map_inter, Finset.card_map] at hcard
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1
      (show (Finset.univ.image (W w) \ Finset.univ.image (W w')).card = 1 by
        rw [Finset.card_sdiff, Finset.inter_comm, hcard,
          Finset.card_image_of_injective _ (hW w).injective]
        rfl)
    obtain ⟨hyw, hyw'⟩ := Finset.mem_sdiff.1 (hy ▸ Finset.mem_singleton_self y)
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hyw
    have hmem : ∀ {v}, Canon.unitVertex v ∈ f w → ∃ i, W w i = v := fun h => by
      simpa [f] using h
    have hoff : ∀ {i}, Canon.unitVertex (W w i) ∈ f w' → i ≠ a := fun h e => by
      rw [e, Finset.mem_map'] at h
      exact hyw' h
    obtain ⟨i, hi⟩ := hmem (hpe (Finset.mem_insert_self _ _))
    obtain ⟨j, hj⟩ := hmem (hpe (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    refine (ih w rfl).tail ⟨a, i, j, fun e => hbc ((hW t).injective (hi ▸ hj ▸ e ▸ rfl)),
      hoff (hi ▸ hqe (Finset.mem_insert_self _ _)),
      hoff (hj ▸ hqe (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hi, hj,
      fun e => hyw' (e ▸ hyw), fun d hd => ?_⟩
    by_contra hd'
    have : W w d ∈ Finset.univ.image (W w) \ Finset.univ.image (W w') :=
      Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simpa using hd'⟩
    rw [hy, Finset.mem_singleton] at this
    exact hd ((hW w).injective this)

/-- **Labelled numbers are the integral points of Haken's cone** of a triangulated three-manifold
with one type of square in a tetrahedron. -/
theorem isLabelledNumbers_iff_mem_hakenCone :
    IsLabelledNumbers W x ↔ IsDiscNumbers x ∧
      (fun i => (normalVector e x i : ℝ)) ∈ hakenCone T.complex := by
  rw [mem_hakenCone_iff, isLabelledNumbers_iff_isMatching hW he
    (isEdgeLinked_of_triangulation hX T hW he)]

end Manifold

end Links5
