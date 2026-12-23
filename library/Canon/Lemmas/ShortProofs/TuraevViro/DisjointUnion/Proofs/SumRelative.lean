/-
The disjoint union of two relative complexes.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedLinks
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Maps

/-!
# Disjoint unions of triangulated cobordisms with corners, combinatorially

Two relative complexes carried into one complex without a common vertex make a relative complex
between the disjoint unions of their ends: its links are those of the two, and so are its
boundary, its orientation and the sides of its discs.

## Main results

* `ShortProofs.TuraevViro.exists_unionRelativeComplex`: the relative complex of the union.
-/

noncomputable section

namespace ShortProofs.TuraevViro

open Set Function PreAbstractSimplicialComplex Geometry Geometry.SimplicialComplex
open _root_.TuraevViro
open ShortProofs.TuraevViroExtended

section Parts

variable {n n₁ n₂ : ℕ} {L : PreAbstractSimplicialComplex (Fin n)}
  {L₁ : PreAbstractSimplicialComplex (Fin n₁)} {L₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {f : Fin n₁ → Fin n} {g : Fin n₂ → Fin n}

/-- The complex without simplices. -/
def noSimplex : PreAbstractSimplicialComplex (Fin 0) :=
  ⟨∅, fun _ h => h.elim⟩

/-- A union without a common vertex is a union along the empty complex. -/
theorem isPushout_of_disjoint (hf : StrictMono f) (hg : StrictMono g) (hdis : ∀ x y, f x ≠ g y)
    (h₁ : ∀ x, {x} ∈ L₁.faces) (h₂ : ∀ x, {x} ∈ L₂.faces) (hL : ∀ x, {x} ∈ L.faces)
    (hfaces : ∀ s, s ∈ L.faces ↔
      (∃ a ∈ L₁.faces, a.image f = s) ∨ ∃ b ∈ L₂.faces, b.image g = s) :
    TuraevViro.Excision.IsPushout noSimplex L₁ L₂ L Fin.elim0 Fin.elim0 f g where
  strictMono_left x := x.elim0
  strictMono_right x := x.elim0
  strictMono_inl := hf
  strictMono_inr := hg
  image_left_mem _ h := h.elim
  image_right_mem _ h := h.elim
  comp_eq x := x.elim0
  faces_iff := hfaces
  common a ha b hb he := by
    obtain ⟨x, hx⟩ := (L₁.isRelLowerSet_faces ha).1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem f hx)
    exact absurd hy.symm (hdis x y)
  singleton_mem_left := h₁
  singleton_mem_right := h₂
  singleton_mem := hL

variable (hfaces : ∀ s, s ∈ L.faces ↔
  (∃ a ∈ L₁.faces, a.image f = s) ∨ ∃ b ∈ L₂.faces, b.image g = s)
  (hf : StrictMono f) (hdis : ∀ x y, f x ≠ g y)

include hfaces hf hdis in
/-- An ordered simplex of the union with a vertex in the first complex lies in it. -/
theorem exists_lift_left {k : ℕ} {v : Fin k → Fin n} (hv : Finset.univ.image v ∈ L.faces)
    {i : Fin k} (hi : v i ∈ range f) :
    ∃ a, f ∘ a = v ∧ Finset.univ.image a ∈ L₁.faces := by
  rcases (hfaces _).1 hv with ⟨t, ht, he⟩ | ⟨t, -, he⟩
  · have hx : ∀ j, ∃ x, f x = v j := fun j => by
      obtain ⟨x, -, hx⟩ :=
        Finset.mem_image.1 (he.ge (Finset.mem_image_of_mem v (Finset.mem_univ j)))
      exact ⟨x, hx⟩
    choose a ha using hx
    refine ⟨a, funext ha, ?_⟩
    rwa [show Finset.univ.image a = t from Finset.image_injective hf.injective (by
      rw [Finset.image_image, show f ∘ a = v from funext ha, he])]
  · obtain ⟨x, hx⟩ := hi
    obtain ⟨y, -, hy⟩ :=
      Finset.mem_image.1 (he.ge (Finset.mem_image_of_mem v (Finset.mem_univ i)))
    exact absurd (hx.trans hy.symm) (hdis x y)

include hfaces hf hdis in
/-- An ordered simplex of the first complex is one of the union exactly when it is one of it. -/
theorem image_comp_mem_iff {k : ℕ} (a : Fin (k + 1) → Fin n₁) :
    Finset.univ.image (f ∘ a) ∈ L.faces ↔ Finset.univ.image a ∈ L₁.faces := by
  refine ⟨fun h => ?_, fun h => (hfaces _).2 (Or.inl ⟨_, h, Finset.image_image⟩)⟩
  obtain ⟨b, hb, hb'⟩ := exists_lift_left hfaces hf hdis h (i := 0) ⟨a 0, rfl⟩
  rwa [hf.injective.comp_left hb] at hb'

end Parts

section Union

variable {n n' m n₁ n₁' m₁ n₂ n₂' m₂ : ℕ} {ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {P₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : ι₁ → Fin n₁'}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₂' : PreAbstractSimplicialComplex (Fin n₂')} {P₂' : Set (Fin 3 → Fin n₂')}
  {v₂' : ι₂ → Fin n₂'}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S₁ : DiscClosure K₁ P₁ v₁}
  {S₁' : DiscClosure K₁' P₁' v₁'} {S₂ : DiscClosure K₂ P₂ v₂} {S₂' : DiscClosure K₂' P₂' v₂'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L₁ : PreAbstractSimplicialComplex (Fin m₁)} {Q₁ : Set (Fin 4 → Fin m₁)}
  {L₂ : PreAbstractSimplicialComplex (Fin m₂)} {Q₂ : Set (Fin 4 → Fin m₂)}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {i₁' : Fin n₁' → Fin n'} {i₂' : Fin n₂' → Fin n'}
  {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} {f₁ : Fin m₁ → Fin m} {f₂ : Fin m₂ → Fin m}

/-- Every vertex of a union of two surfaces is a vertex of one of them. -/
theorem IsDisjointUnion.bijective_vertices (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) :
    Bijective (Sum.elim i₁ i₂) := by
  refine ⟨h.left.strictMono.injective.sumElim h.right.strictMono.injective h.disjoint, fun x => ?_⟩
  rcases h.cover _ (S.singleton_mem_faces x) with ⟨a, -, he⟩ | ⟨a, -, he⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.ge (Finset.mem_singleton_self x))
    exact ⟨Sum.inl y, hy⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.ge (Finset.mem_singleton_self x))
    exact ⟨Sum.inr y, hy⟩

/-- The vertices of an end of a union, read in the union. -/
theorem exists_endMap (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂)
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) (hdis : ∀ x y, f₁ x ≠ f₂ y)
    {e₁ : Fin n₁ → Fin m₁} {e₂ : Fin n₂ → Fin m₂} (he₁ : StrictMono e₁) (he₂ : StrictMono e₂)
    (hord : ∀ x y, i₁ x < i₂ y ↔ f₁ (e₁ x) < f₂ (e₂ y)) :
    ∃ e : Fin n → Fin m, StrictMono e ∧ (∀ x, e (i₁ x) = f₁ (e₁ x)) ∧
      ∀ y, e (i₂ y) = f₂ (e₂ y) := by
  let eV := Equiv.ofBijective _ h.bijective_vertices
  let e : Fin n → Fin m := fun z => Sum.elim (f₁ ∘ e₁) (f₂ ∘ e₂) (eV.symm z)
  have hl : ∀ x, e (i₁ x) = f₁ (e₁ x) := fun x =>
    congrArg (Sum.elim (f₁ ∘ e₁) (f₂ ∘ e₂)) (eV.symm_apply_apply (Sum.inl x))
  have hr : ∀ y, e (i₂ y) = f₂ (e₂ y) := fun y =>
    congrArg (Sum.elim (f₁ ∘ e₁) (f₂ ∘ e₂)) (eV.symm_apply_apply (Sum.inr y))
  refine ⟨e, fun a b hab => ?_, hl, hr⟩
  obtain ⟨x | x, rfl⟩ := h.bijective_vertices.2 a <;>
    obtain ⟨y | y, rfl⟩ := h.bijective_vertices.2 b <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
  · rw [hl, hl]
    exact hf₁ (he₁ (h.left.strictMono.lt_iff_lt.1 hab))
  · rw [hl, hr]
    exact (hord x y).1 hab
  · rw [hr, hl]
    exact (hdis _ _).lt_or_gt.resolve_left fun hh => hab.asymm ((hord y x).2 hh)
  · rw [hr, hr]
    exact hf₂ (he₂ (h.right.strictMono.lt_iff_lt.1 hab))

/-- The sides of a disc of the first part, read in the union. -/
theorem IsDisjointUnion.walk_left (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (a : ι₁) :
    StringNet.walk S.toMap (S.base.1 (Sum.inr (j₁ a))) =
      (StringNet.walk S₁.toMap (S₁.base.1 (Sum.inr a))).map h.left.mapDart :=
  (h.left.embedding.walk_map (Sum.inr a)).symm

/-- The sides of a disc of the second part, read in the union. -/
theorem IsDisjointUnion.walk_right (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (a : ι₂) :
    StringNet.walk S.toMap (S.base.1 (Sum.inr (j₂ a))) =
      (StringNet.walk S₂.toMap (S₂.base.1 (Sum.inr a))).map h.right.mapDart :=
  (h.right.embedding.walk_map (Sum.inr a)).symm

/-- An increasing ordering of a triangle of a part is positive in the whole when it is in the
part. -/
theorem IsPart.orientation_comp (h : IsPart S S₁ i₁ j₁) {t : Fin 3 → Fin n₁} (ht : StrictMono t)
    (hK : Finset.univ.image t ∈ K₁.faces) : i₁ ∘ t ∈ P ↔ t ∈ P₁ := by
  have hset : ({t 0, t 1, t 2} : Finset (Fin n₁)) = Finset.univ.image t := by
    ext z
    simp [Fin.exists_fin_succ, eq_comm]
  have := h.orientation ⟨(t 0, t 1, t 2), ht (by decide), ht (by decide), hset ▸ hK⟩
  rwa [show (![i₁ (t 0), i₁ (t 1), i₁ (t 2)] : Fin 3 → Fin n) = i₁ ∘ t from
      funext fun i => by fin_cases i <;> rfl,
    show (![t 0, t 1, t 2] : Fin 3 → Fin n₁) = t from
      funext fun i => by fin_cases i <;> rfl] at this

open Classical in
/-- **Two relative complexes without a common vertex make one of the unions of their ends.** -/
theorem exists_unionRelativeComplex (hS : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂)
    (hS' : IsDisjointUnion S' S₁' S₂' i₁' i₂' j₁ j₂) (W₁ : RelativeComplex S₁ S₁' L₁ Q₁)
    (W₂ : RelativeComplex S₂ S₂' L₂ Q₂) (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (hdis : ∀ x y, f₁ x ≠ f₂ y)
    (hord : ∀ x y, i₁ x < i₂ y ↔ f₁ (W₁.source x) < f₂ (W₂.source y))
    (hord' : ∀ x y, i₁' x < i₂' y ↔ f₁ (W₁.target x) < f₂ (W₂.target y))
    (hcov : ∀ z, z ∈ range f₁ ∨ z ∈ range f₂)
    (hfaces : ∀ s, s ∈ L.faces ↔
      (∃ a ∈ L₁.faces, a.image f₁ = s) ∨ ∃ b ∈ L₂.faces, b.image f₂ = s)
    (hQ : ∀ u ∈ Q, Injective u ∧ Finset.univ.image u ∈ L.faces)
    (hQ₁ : ∀ u : Fin 4 → Fin m₁, f₁ ∘ u ∈ Q ↔ u ∈ Q₁)
    (hQ₂ : ∀ u : Fin 4 → Fin m₂, f₂ ∘ u ∈ Q ↔ u ∈ Q₂) :
    ∃ W : RelativeComplex S S' L Q,
      IsDisjointUnionComplex W W₁ W₂ i₁ i₂ i₁' i₂' f₁ f₂ := by
  have hfaces' : ∀ s, s ∈ L.faces ↔
      (∃ b ∈ L₂.faces, b.image f₂ = s) ∨ ∃ a ∈ L₁.faces, a.image f₁ = s :=
    fun s => (hfaces s).trans or_comm
  have hdis' : ∀ y x, f₂ y ≠ f₁ x := fun y x => (hdis x y).symm
  have hsingle : ∀ z, {z} ∈ L.faces := fun z => by
    rcases hcov z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (hfaces _).2 (Or.inl ⟨{x}, W₁.singleton_mem x, Finset.image_singleton f₁ x⟩)
    · exact (hfaces _).2 (Or.inr ⟨{x}, W₂.singleton_mem x, Finset.image_singleton f₂ x⟩)
  have hp := isPushout_of_disjoint hf₁ hf₂ hdis W₁.singleton_mem W₂.singleton_mem hsingle hfaces
  obtain ⟨src, hsrc, hsl, hsr⟩ :=
    exists_endMap hS hf₁ hf₂ hdis W₁.source_strictMono W₂.source_strictMono hord
  obtain ⟨tgt, htgt, htl, htr⟩ :=
    exists_endMap hS' hf₁ hf₂ hdis W₁.target_strictMono W₂.target_strictMono hord'
  have hsrcL : ∀ a : Finset (Fin n₁), (a.image i₁).image src = (a.image W₁.source).image f₁ :=
    fun a => by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => hsl x
  have hsrcR : ∀ a : Finset (Fin n₂), (a.image i₂).image src = (a.image W₂.source).image f₂ :=
    fun a => by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => hsr x
  have htgtL : ∀ a : Finset (Fin n₁'), (a.image i₁').image tgt = (a.image W₁.target).image f₁ :=
    fun a => by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => htl x
  have htgtR : ∀ a : Finset (Fin n₂'), (a.image i₂').image tgt = (a.image W₂.target).image f₂ :=
    fun a => by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => htr x
  -- the boundary of the union consists of the two boundaries
  have hbd : ∀ s : Finset (Fin m),
      (s.image fun x => Finsupp.single x (1 : ℝ)) ∈
          ((onFinsupp (𝕜 := ℝ) L).boundary 3).faces ↔
        (∃ t : Finset (Fin m₁), (t.image fun x => Finsupp.single x (1 : ℝ)) ∈
            ((onFinsupp (𝕜 := ℝ) L₁).boundary 3).faces ∧ t.image f₁ = s) ∨
          ∃ t : Finset (Fin m₂), (t.image fun x => Finsupp.single x (1 : ℝ)) ∈
            ((onFinsupp (𝕜 := ℝ) L₂).boundary 3).faces ∧ t.image f₂ = s := by
    intro s
    simp only [ShortProofs.TuraevViroExtended.mem_boundary_onFinsupp_iff]
    have hl := fun (u : Finset (Fin m₁)) (hu : u ∈ L₁.faces) (hc : u.card = 3) =>
      existsUnique_image_iff hp (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) hu hc
    have hr := fun (u : Finset (Fin m₂)) (hu : u ∈ L₂.faces) (hc : u.card = 3) =>
      existsUnique_image_iff (isPushout_swap hp) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ h => h.elim) hu hc
    constructor
    · rintro ⟨hs, u, hu, hsu, huc, hex⟩
      rcases (hfaces u).1 hu with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [Finset.card_image_of_injective _ hf₁.injective] at huc
        obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.1 hsu
        exact Or.inl ⟨s', ⟨mem_faces_of_subset ht hs'
          (Finset.image_nonempty.1 (L.isRelLowerSet_faces hs).1), t, ht, hs', huc,
          ((hl t ht huc).1 hex).1⟩, rfl⟩
      · rw [Finset.card_image_of_injective _ hf₂.injective] at huc
        obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.1 hsu
        exact Or.inr ⟨s', ⟨mem_faces_of_subset ht hs'
          (Finset.image_nonempty.1 (L.isRelLowerSet_faces hs).1), t, ht, hs', huc,
          ((hr t ht huc).1 hex).1⟩, rfl⟩
    · rintro (⟨t, ⟨ht, u, hu, htu, huc, hex⟩, rfl⟩ | ⟨t, ⟨ht, u, hu, htu, huc, hex⟩, rfl⟩)
      · exact ⟨(hfaces _).2 (Or.inl ⟨t, ht, rfl⟩), u.image f₁, (hfaces _).2 (Or.inl ⟨u, hu, rfl⟩),
          Finset.image_subset_image htu,
          (Finset.card_image_of_injective _ hf₁.injective).trans huc,
          (hl u hu huc).2 ⟨hex, fun _ h => h.elim⟩⟩
      · exact ⟨(hfaces _).2 (Or.inr ⟨t, ht, rfl⟩), u.image f₂, (hfaces _).2 (Or.inr ⟨u, hu, rfl⟩),
          Finset.image_subset_image htu,
          (Finset.card_image_of_injective _ hf₂.injective).trans huc,
          (hr u hu huc).2 ⟨hex, fun _ h => h.elim⟩⟩
  have hman : (onFinsupp (𝕜 := ℝ) L).IsCombinatorialManifoldWithBoundary 3 := by
    have hL := isBasisRealization_standard L
    have key : (standardRealization L).IsCombinatorialManifoldWithBoundary 3 := by
      refine ⟨finite_standard L, fun p hpv => ?_⟩
      obtain ⟨z, -, rfl⟩ := hL.exists_single_eq_of_mem_vertices hpv
      show ((standardRealization L).link {Pi.single z 1}).IsCombinatorialSphere 2 ∨ _
      have he : (standardRealization L).link {Pi.single z 1} =
          standardRealization (L.link {z}) :=
        SimplicialComplex.ext ((hL.link z).trans (isBasisRealization_standard (L.link {z})).symm)
      rw [he]
      rcases hcov z with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · have hl := link_eq_map_link hp (x := x) (fun ⟨y, _⟩ => y.elim0)
        exact (link_sphere_or_ball W₁ x).imp
          (isCombinatorialSphere_and_ball_image hf₁.injective hl).1
          (isCombinatorialSphere_and_ball_image hf₁.injective hl).2
      · have hl := link_eq_map_link (isPushout_swap hp) (x := x) (fun ⟨y, _⟩ => y.elim0)
        exact (link_sphere_or_ball W₂ x).imp
          (isCombinatorialSphere_and_ball_image hf₂.injective hl).1
          (isCombinatorialSphere_and_ball_image hf₂.injective hl).2
    convert (hL.isCombinatorialManifoldWithBoundary_iff 3).1 key
  have hori : L.IsOrientation Q := by
    refine ⟨hQ, fun u hu huL π => ?_, fun u w hu huL hw hwL h0 he => ?_, Set.toFinite _, ?_⟩
    · rcases hcov (u 0) with hx | hx
      · obtain ⟨a, rfl, ha⟩ := exists_lift_left hfaces hf₁ hdis huL hx
        rw [comp_assoc, hQ₁, hQ₁]
        exact W₁.isOrientation.2.1 a hu.of_comp ha π
      · obtain ⟨a, rfl, ha⟩ := exists_lift_left hfaces' hf₂ hdis' huL hx
        rw [comp_assoc, hQ₂, hQ₂]
        exact W₂.isOrientation.2.1 a hu.of_comp ha π
    · rcases hcov (u 1) with hx | hx
      · obtain ⟨a, rfl, ha⟩ := exists_lift_left hfaces hf₁ hdis huL hx
        obtain ⟨b, rfl, hb⟩ := exists_lift_left hfaces hf₁ hdis hwL (i := 1)
          ((he 1 (by decide)) ▸ hx)
        rw [hQ₁, hQ₁]
        exact W₁.isOrientation.2.2.1 a b hu.of_comp ha hw.of_comp hb
          (fun e => h0 (congrArg f₁ e)) fun i hi => hf₁.injective (he i hi)
      · obtain ⟨a, rfl, ha⟩ := exists_lift_left hfaces' hf₂ hdis' huL hx
        obtain ⟨b, rfl, hb⟩ := exists_lift_left hfaces' hf₂ hdis' hwL (i := 1)
          ((he 1 (by decide)) ▸ hx)
        rw [hQ₂, hQ₂]
        exact W₂.isOrientation.2.2.1 a b hu.of_comp ha hw.of_comp hb
          (fun e => h0 (congrArg f₂ e)) fun i hi => hf₂.injective (he i hi)
    · intro s hs
      rcases (hfaces s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      exacts [Finset.card_image_le.trans (W₁.isOrientation.2.2.2.2 t ht),
        Finset.card_image_le.trans (W₂.isOrientation.2.2.2.2 t ht)]
  let W : RelativeComplex S S' L Q :=
    { source := src
      target := tgt
      source_strictMono := hsrc
      target_strictMono := htgt
      singleton_mem := hsingle
      isManifold := hman
      isOrientation := hori
      boundary_faces := fun s => by
        rw [hbd]
        constructor
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · rcases (W₁.boundary_faces t).1 ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
            exacts [Or.inl ⟨_, hS.left.image_mem a ha, hsrcL a⟩,
              Or.inr ⟨_, hS'.left.image_mem a ha, htgtL a⟩]
          · rcases (W₂.boundary_faces t).1 ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
            exacts [Or.inl ⟨_, hS.right.image_mem a ha, hsrcR a⟩,
              Or.inr ⟨_, hS'.right.image_mem a ha, htgtR a⟩]
        · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
          · rcases hS.cover a ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
            exacts [Or.inl ⟨_, (W₁.boundary_faces _).2 (Or.inl ⟨b, hb, rfl⟩), (hsrcL b).symm⟩,
              Or.inr ⟨_, (W₂.boundary_faces _).2 (Or.inl ⟨b, hb, rfl⟩), (hsrcR b).symm⟩]
          · rcases hS'.cover a ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
            exacts [Or.inl ⟨_, (W₁.boundary_faces _).2 (Or.inr ⟨b, hb, rfl⟩), (htgtL b).symm⟩,
              Or.inr ⟨_, (W₂.boundary_faces _).2 (Or.inr ⟨b, hb, rfl⟩), (htgtR b).symm⟩]
      common_faces := fun a ha a' ha' he => by
        rcases hS.cover a ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
          rcases hS'.cover a' ha' with ⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩
        · rw [hsrcL, htgtL] at he
          obtain ⟨j, d, hd, hsub⟩ :=
            W₁.common_faces b hb b' hb' (Finset.image_injective hf₁.injective he)
          refine ⟨j₁ j, hS.left.mapDart d, ?_, ?_⟩
          · rw [hS.walk_left]
            exact List.mem_map.2 ⟨d, hd, rfl⟩
          · refine (Finset.image_subset_image hsub).trans (le_of_eq ?_)
            simp [IsPart.mapDart]
        · rw [hsrcL, htgtR] at he
          obtain ⟨x, hx⟩ := (((K₁.isRelLowerSet_faces hb).1.image W₁.source).image f₁)
          obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
          obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (he ▸ hx)
          exact absurd (hy.trans hz.symm) (hdis y z)
        · rw [hsrcR, htgtL] at he
          obtain ⟨x, hx⟩ := (((K₂.isRelLowerSet_faces hb).1.image W₂.source).image f₂)
          obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
          obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (he ▸ hx)
          exact absurd (hy.trans hz.symm) (hdis' y z)
        · rw [hsrcR, htgtR] at he
          obtain ⟨j, d, hd, hsub⟩ :=
            W₂.common_faces b hb b' hb' (Finset.image_injective hf₂.injective he)
          refine ⟨j₂ j, hS.right.mapDart d, ?_, ?_⟩
          · rw [hS.walk_right]
            exact List.mem_map.2 ⟨d, hd, rfl⟩
          · refine (Finset.image_subset_image hsub).trans (le_of_eq ?_)
            simp [IsPart.mapDart]
      source_orientation := fun t w ht hK hw hL => by
        obtain ⟨x | x, hx⟩ := hS.bijective_vertices.2 (t 0)
        · obtain ⟨t₁, rfl, hK₁⟩ := exists_lift_left (L := K) (L₁ := K₁) (L₂ := K₂)
            (fun s => ⟨fun h => hS.cover s h, fun h => h.elim
              (fun ⟨a, ha, he⟩ => he ▸ hS.left.image_mem a ha)
              fun ⟨a, ha, he⟩ => he ▸ hS.right.image_mem a ha⟩)
            hS.left.strictMono hS.disjoint hK ⟨x, hx⟩
          obtain ⟨u, hu, huL⟩ := exists_lift_left hfaces hf₁ hdis hL (i := 0)
            ⟨W₁.source (t₁ 0), (hsl _).symm⟩
          have hu' : ∀ i, f₁ (u i) = _ := fun i => congrFun hu i
          have hv : u = ![W₁.source (t₁ 0), W₁.source (t₁ 1), W₁.source (t₁ 2), u 3] :=
            funext fun i => by
              fin_cases i
              exacts [hf₁.injective ((hu' 0).trans (hsl _)),
                hf₁.injective ((hu' 1).trans (hsl _)), hf₁.injective ((hu' 2).trans (hsl _)), rfl]
          have ht₁ : StrictMono t₁ := fun a b h => hS.left.strictMono.lt_iff_lt.1 (ht h)
          have hw₁ : u 3 ∉ range (W₁.source ∘ t₁) := fun ⟨i, hi⟩ =>
            hw ⟨i, (hsl _).trans ((congrArg f₁ hi).trans (hu' 3))⟩
          rw [← hu, hQ₁, hv, W₁.source_orientation t₁ (u 3) ht₁ hK₁ hw₁ (hv ▸ huL),
            hS.left.orientation_comp ht₁ hK₁]
        · obtain ⟨t₁, rfl, hK₁⟩ := exists_lift_left (L := K) (L₁ := K₂) (L₂ := K₁)
            (fun s => ⟨fun h => (hS.cover s h).symm, fun h => h.elim
              (fun ⟨a, ha, he⟩ => he ▸ hS.right.image_mem a ha)
              fun ⟨a, ha, he⟩ => he ▸ hS.left.image_mem a ha⟩)
            hS.right.strictMono (fun a b e => hS.disjoint b a e.symm) hK ⟨x, hx⟩
          obtain ⟨u, hu, huL⟩ := exists_lift_left hfaces' hf₂ hdis' hL (i := 0)
            ⟨W₂.source (t₁ 0), (hsr _).symm⟩
          have hu' : ∀ i, f₂ (u i) = _ := fun i => congrFun hu i
          have hv : u = ![W₂.source (t₁ 0), W₂.source (t₁ 1), W₂.source (t₁ 2), u 3] :=
            funext fun i => by
              fin_cases i
              exacts [hf₂.injective ((hu' 0).trans (hsr _)),
                hf₂.injective ((hu' 1).trans (hsr _)), hf₂.injective ((hu' 2).trans (hsr _)), rfl]
          have ht₁ : StrictMono t₁ := fun a b h => hS.right.strictMono.lt_iff_lt.1 (ht h)
          have hw₁ : u 3 ∉ range (W₂.source ∘ t₁) := fun ⟨i, hi⟩ =>
            hw ⟨i, (hsr _).trans ((congrArg f₂ hi).trans (hu' 3))⟩
          rw [← hu, hQ₂, hv, W₂.source_orientation t₁ (u 3) ht₁ hK₁ hw₁ (hv ▸ huL),
            hS.right.orientation_comp ht₁ hK₁]
      target_orientation := fun t w ht hK hw hL => by
        obtain ⟨x | x, hx⟩ := hS'.bijective_vertices.2 (t 0)
        · obtain ⟨t₁, rfl, hK₁⟩ := exists_lift_left (L := K') (L₁ := K₁') (L₂ := K₂')
            (fun s => ⟨fun h => hS'.cover s h, fun h => h.elim
              (fun ⟨a, ha, he⟩ => he ▸ hS'.left.image_mem a ha)
              fun ⟨a, ha, he⟩ => he ▸ hS'.right.image_mem a ha⟩)
            hS'.left.strictMono hS'.disjoint hK ⟨x, hx⟩
          obtain ⟨u, hu, huL⟩ := exists_lift_left hfaces hf₁ hdis hL (i := 0)
            ⟨W₁.target (t₁ 0), (htl _).symm⟩
          have hu' : ∀ i, f₁ (u i) = _ := fun i => congrFun hu i
          have hv : u = ![W₁.target (t₁ 0), W₁.target (t₁ 1), W₁.target (t₁ 2), u 3] :=
            funext fun i => by
              fin_cases i
              exacts [hf₁.injective ((hu' 0).trans (htl _)),
                hf₁.injective ((hu' 1).trans (htl _)), hf₁.injective ((hu' 2).trans (htl _)), rfl]
          have ht₁ : StrictMono t₁ := fun a b h => hS'.left.strictMono.lt_iff_lt.1 (ht h)
          have hw₁ : u 3 ∉ range (W₁.target ∘ t₁) := fun ⟨i, hi⟩ =>
            hw ⟨i, (htl _).trans ((congrArg f₁ hi).trans (hu' 3))⟩
          rw [← hu, hQ₁, hv, W₁.target_orientation t₁ (u 3) ht₁ hK₁ hw₁ (hv ▸ huL),
            hS'.left.orientation_comp ht₁ hK₁]
        · obtain ⟨t₁, rfl, hK₁⟩ := exists_lift_left (L := K') (L₁ := K₂') (L₂ := K₁')
            (fun s => ⟨fun h => (hS'.cover s h).symm, fun h => h.elim
              (fun ⟨a, ha, he⟩ => he ▸ hS'.right.image_mem a ha)
              fun ⟨a, ha, he⟩ => he ▸ hS'.left.image_mem a ha⟩)
            hS'.right.strictMono (fun a b e => hS'.disjoint b a e.symm) hK ⟨x, hx⟩
          obtain ⟨u, hu, huL⟩ := exists_lift_left hfaces' hf₂ hdis' hL (i := 0)
            ⟨W₂.target (t₁ 0), (htr _).symm⟩
          have hu' : ∀ i, f₂ (u i) = _ := fun i => congrFun hu i
          have hv : u = ![W₂.target (t₁ 0), W₂.target (t₁ 1), W₂.target (t₁ 2), u 3] :=
            funext fun i => by
              fin_cases i
              exacts [hf₂.injective ((hu' 0).trans (htr _)),
                hf₂.injective ((hu' 1).trans (htr _)), hf₂.injective ((hu' 2).trans (htr _)), rfl]
          have ht₁ : StrictMono t₁ := fun a b h => hS'.right.strictMono.lt_iff_lt.1 (ht h)
          have hw₁ : u 3 ∉ range (W₂.target ∘ t₁) := fun ⟨i, hi⟩ =>
            hw ⟨i, (htr _).trans ((congrArg f₂ hi).trans (hu' 3))⟩
          rw [← hu, hQ₂, hv, W₂.target_orientation t₁ (u 3) ht₁ hK₁ hw₁ (hv ▸ huL),
            hS'.right.orientation_comp ht₁ hK₁]
      disc_sides := fun j => by
        obtain ⟨a | a, rfl⟩ := hS.discs.2 j
        · simp only [Sum.elim_inl]
          rw [hS.walk_left, hS'.walk_left, List.map_map, List.map_map]
          have h := congrArg (List.map (Prod.map f₁ f₁)) (W₁.disc_sides a)
          simp only [List.map_map] at h
          refine Eq.trans (List.map_congr_left fun d _ => ?_)
            (h.trans (List.map_congr_left fun d _ => ?_))
          · exact Prod.ext (hsl _) (hsl _)
          · exact (Prod.ext (htl _) (htl _)).symm
        · simp only [Sum.elim_inr]
          rw [hS.walk_right, hS'.walk_right, List.map_map, List.map_map]
          have h := congrArg (List.map (Prod.map f₂ f₂)) (W₂.disc_sides a)
          simp only [List.map_map] at h
          refine Eq.trans (List.map_congr_left fun d _ => ?_)
            (h.trans (List.map_congr_left fun d _ => ?_))
          · exact Prod.ext (hsr _) (hsr _)
          · exact (Prod.ext (htr _) (htr _)).symm }
  exact ⟨W, ⟨hf₁, hf₂, hdis, hfaces, hsl, hsr, htl, htr, fun σ => hQ₁ σ.toFun,
    fun σ => hQ₂ σ.toFun⟩⟩

end Union

end ShortProofs.TuraevViro
