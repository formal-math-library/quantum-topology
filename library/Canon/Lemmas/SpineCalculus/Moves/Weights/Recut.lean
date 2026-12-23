/-
A region cut in another way into tetrahedra with the same vertices.
-/
import Canon.Lemmas.SpineCalculus.Moves.Weights.FlipWeights
import Canon.Lemmas.SpineCalculus.Moves.Weights.Rigidity

/-!
# Recutting a region

Finitely many named vertices and a list of sets of names describe how a region is cut into
tetrahedra, as long as the weights at the vertices separate its points. A flip inside the region
changes the list by a rule on the names. Two recuttings with one list are isotopic when some
recutting makes the region a cone at one vertex and the weights on the base of this cone are those
of the first triangulation in all of them.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Recut`: a region cut in another way.
* `SpineCalculus.LinkedTriangulation.flipCells`: the lists across a flip.

## Main results

* `SpineCalculus.LinkedTriangulation.Recut.flip`: a flip inside the region.
* `SpineCalculus.LinkedTriangulation.Recut.exists_isotopy`: one list, isotopic triangulations.
-/

noncomputable section

open Finset TuraevViro QuantumHyperbolic SpineCalculus.Flip
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- The weights tell the points of one tetrahedron apart. -/
theorem tetMap_eq_of_pointWeight_eq {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {t : T.Tet}
    {x y : stdSimplex ℝ (Fin 4)}
    (h : pointWeight hT (tetMap hT t x) = pointWeight hT (tetMap hT t y)) : x = y :=
  Subtype.ext <| funext fun a => by
    have := congrFun h (cornerPoint hT t a)
    rwa [pointWeight_tetMap_cornerPoint, pointWeight_tetMap_cornerPoint] at this

/-- A point without weight at the corner opposite a side is a point of the tetrahedron beyond
it. -/
theorem exists_tetMap_neighbour_eq {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {t : T.Tet}
    {a : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (hx : pointWeight hT (tetMap hT t x) (cornerPoint hT t a) = 0) :
    ∃ y, tetMap hT (T.neighbourSide t a).1 y = tetMap hT t x := by
  rw [pointWeight_tetMap_cornerPoint] at hx
  refine ⟨renamePoint (T.gluingPerm t a) x,
    (point_neighbourSide T hT.1 t a x _ hx fun c => ?_).symm⟩
  show x.1 ((T.gluingPerm t a).symm (T.gluingPerm t a c)) = x.1 c
  rw [Equiv.symm_apply_apply]

/-- Across a side whose opposite corner the other tetrahedron lacks, weights tell points apart. -/
theorem tetMap_eq_of_neighbour {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {t u : T.Tet}
    {a : Fin 4} (hu : (T.neighbourSide t a).1 = u)
    (hau : ∀ b, cornerPoint hT u b ≠ cornerPoint hT t a) {x y : stdSimplex ℝ (Fin 4)}
    (h : pointWeight hT (tetMap hT t x) = pointWeight hT (tetMap hT u y)) :
    tetMap hT t x = tetMap hT u y := by
  obtain ⟨z, hz⟩ := exists_tetMap_neighbour_eq (hT := hT) (t := t) (a := a) (x := x)
    ((congrFun h _).trans (pointWeight_tetMap_of_ne hT hau y))
  subst hu
  rw [← hz] at h ⊢
  rw [tetMap_eq_of_pointWeight_eq h]

namespace LinkedTriangulation

variable {n : ℕ}

/-- The names of the old and of the new tetrahedra of a flip at the names `A ∪ B`. -/
def flipCells (A B : Finset (Fin n)) (cells : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  (cells \ A.image fun i => (A ∪ B).erase i) ∪ B.image fun i => (A ∪ B).erase i

/-- `Y` differs from `T` only in the region `R`, which it cuts into tetrahedra with the named
vertices of `cells`; its weights separate the points of the region, and are those of `T` on the
link and at the points whose weights in `T` are carried by one of `faces`. -/
structure Recut (T : LinkedTriangulation M) (R : Set M) (pt : Fin n → M)
    (faces cells : Finset (Finset (Fin n))) (Y : LinkedTriangulation M) : Prop where
  /-- The region is made of tetrahedra. -/
  isRegion : IsRegion Y.quasiRegular R
  /-- Weights separate its points. -/
  injOn : Set.InjOn (pointWeight Y.quasiRegular) R
  /-- Each tetrahedron there has named vertices. -/
  exists_cell : ∀ t ∈ cellsIn Y.quasiRegular R, ∃ c ∈ cells,
    Set.range (cornerPoint Y.quasiRegular t) = pt '' ↑c
  /-- Each set of names is a tetrahedron there. -/
  exists_tet : ∀ c ∈ cells, ∃ t ∈ cellsIn Y.quasiRegular R,
    Set.range (cornerPoint Y.quasiRegular t) = pt '' ↑c
  /-- Nothing changes off the region. -/
  agreesOff : AgreesOff T Y R
  /-- The link stays. -/
  carrier_eq : Y.carrier = T.carrier
  /-- The weights on the link stay. -/
  weight_carrier : ∀ m ∈ T.carrier, pointWeight Y.quasiRegular m = pointWeight T.quasiRegular m
  /-- The weights on the faces stay. -/
  weight_face : ∀ m ∈ R, ∀ f ∈ faces,
    (∀ c, c ∉ pt '' ↑f → pointWeight T.quasiRegular m c = 0) →
      pointWeight Y.quasiRegular m = pointWeight T.quasiRegular m

variable {T : LinkedTriangulation M} {R : Set M} {pt : Fin n → M}
  {faces cells cells' : Finset (Finset (Fin n))} {Y Z : LinkedTriangulation M}

/-- A triangulation is a recutting of itself. -/
theorem Recut.refl (hR : IsRegion T.quasiRegular R)
    (hinj : Set.InjOn (pointWeight T.quasiRegular) R)
    (hcell : ∀ t ∈ cellsIn T.quasiRegular R, ∃ c ∈ cells,
      Set.range (cornerPoint T.quasiRegular t) = pt '' ↑c)
    (htet : ∀ c ∈ cells, ∃ t ∈ cellsIn T.quasiRegular R,
      Set.range (cornerPoint T.quasiRegular t) = pt '' ↑c) :
    Recut T R pt faces cells T :=
  ⟨hR, hinj, hcell, htet, fun t _ => ⟨t, 1, fun _ => by rw [renamePoint_one]⟩, rfl,
    fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

variable [T2Space M]

omit [T2Space M] in
/-- The corners of an old tetrahedron of a flip are the vertices of all names but one. -/
theorem FlipSite.range_cornerPoint_tet {X : LinkedTriangulation M} {P : Finset (Fin 5)}
    (s : X.FlipSite P) (p : ↥P) :
    Set.range (cornerPoint X.quasiRegular (s.tet p)) = s.nameVertex '' {v | v ≠ (p : Fin 5)} := by
  ext m
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, name_ne _ _ _, (s.cornerPoint_tet p a).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, s.cornerPoint_place (Ne.symm hv)⟩

/-- The corners of a new tetrahedron of a flip are the vertices of all names but one. -/
theorem FlipSite.range_cornerPoint_inr {X : LinkedTriangulation M} {P : Finset (Fin 5)}
    (s : X.FlipSite P) (ord : ↥Pᶜ → Equiv.Perm (Fin 4)) (q : ↥Pᶜ) :
    Set.range (cornerPoint (s.flip ord).quasiRegular (.inr q)) =
      s.nameVertex '' {v | v ≠ (q : Fin 5)} := by
  ext m
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, name_ne _ _ _, (s.cornerPoint_flip_inr ord q a).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨place q (ord q) v, by rw [s.cornerPoint_flip_inr ord, name_place _ hv]⟩

/-- A flip in the region changes the list by the rule on names. -/
theorem Recut.flip {X : LinkedTriangulation M} (H : Recut T R pt faces cells X)
    (hpt : Function.Injective pt) {P : Finset (Fin 5)} (s : X.FlipSite P)
    (ord : ↥Pᶜ → Equiv.Perm (Fin 4))
    (hs : ∀ p, s.tet p ∈ cellsIn X.quasiRegular R) {A B : Finset (Fin n)}
    (hA : s.nameVertex '' ↑P = pt '' ↑A) (hB : s.nameVertex '' ↑Pᶜ = pt '' ↑B)
    (hkept : ∀ c ∈ cells, c ∉ A.image (fun i => (A ∪ B).erase i) → ∃ i ∈ A, i ∉ c)
    (hfaces : ∀ f ∈ faces, ∃ i ∈ B, i ∉ f) :
    Recut T R pt faces (flipCells A B cells) (s.flip ord) := by
  classical
  have hinj := s.nameVertex_injective
  have hAB : s.nameVertex '' (Set.univ : Set (Fin 5)) = pt '' (↑A ∪ ↑B) := by
    rw [Set.image_union, ← hA, ← hB, ← Set.image_union, coe_compl, Set.union_compl_self]
  -- the names of the tetrahedron that misses a name
  have hmiss : ∀ (v : Fin 5) (i : Fin n), s.nameVertex v = pt i →
      s.nameVertex '' {w | w ≠ v} = pt '' ↑((A ∪ B).erase i) := fun v i hv => by
    rw [show {w | w ≠ v} = Set.univ \ {v} by ext; simp, Set.image_sdiff hinj, hAB,
      Set.image_singleton, hv, ← Set.image_singleton, ← Set.image_sdiff hpt, coe_erase, coe_union]
  have hP : ∀ p : ↥P, ∃ i ∈ A, s.nameVertex p = pt i := fun p => by
    obtain ⟨i, hi, h⟩ := hA.subset ⟨p, p.2, rfl⟩
    exact ⟨i, hi, h.symm⟩
  have hA' : ∀ i ∈ A, ∃ p : ↥P, s.nameVertex p = pt i := fun i hi => by
    obtain ⟨p, hp, h⟩ := hA.symm.subset ⟨i, hi, rfl⟩
    exact ⟨⟨p, hp⟩, h⟩
  have hold : ∀ t ∈ cellsIn X.quasiRegular R, t ∉ Set.range s.tet → ∀ c : Finset (Fin n),
      Set.range (cornerPoint X.quasiRegular t) = pt '' ↑c →
        c ∉ A.image fun i => (A ∪ B).erase i := by
    intro t ht htr c hc hmem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hmem
    obtain ⟨p, hp⟩ := hA' i hi
    refine htr ⟨p, (eq_of_range_cornerPoint_eq H.injOn ht (hs p) ?_).symm⟩
    rw [hc, s.range_cornerPoint_tet, hmiss _ _ hp]
  refine ⟨s.isRegion_flip ord H.isRegion hs,
    s.injOn_pointWeight_flip ord H.isRegion hs H.injOn fun t ht htr => ?_, ?_, ?_,
    H.agreesOff.trans fun t ht => ?_, (s.carrier_flip ord).trans H.carrier_eq, fun m hm => ?_,
    fun m hm f hf h0 => ?_⟩
  · obtain ⟨c, hc, hr⟩ := H.exists_cell t ht
    obtain ⟨i, hi, hic⟩ := hkept c hc (hold t ht htr c hr)
    obtain ⟨p, hp⟩ := hA' i hi
    refine ⟨p, fun a ha => hic ?_⟩
    obtain ⟨j, hj, hj'⟩ := hr.subset (Set.mem_range_self a)
    exact hpt (hj'.trans (ha.trans hp)) ▸ hj
  · rintro (t | q) ht
    · obtain ⟨c, hc, hr⟩ := H.exists_cell t.1 ht
      exact ⟨c, mem_union_left _ (mem_sdiff.2 ⟨hc, hold t.1 ht t.2 c hr⟩), hr⟩
    · obtain ⟨i, hi, h⟩ := hB.subset ⟨(q : Fin 5), q.2, rfl⟩
      exact ⟨_, mem_union_right _ (Finset.mem_image_of_mem _ hi),
        (s.range_cornerPoint_inr ord q).trans (hmiss _ _ h.symm)⟩
  · intro c hc
    rcases mem_union.1 hc with hc | hc
    · obtain ⟨hc, hcA⟩ := mem_sdiff.1 hc
      obtain ⟨t, ht, hr⟩ := H.exists_tet c hc
      have htr : t ∉ Set.range s.tet := by
        rintro ⟨p, rfl⟩
        obtain ⟨i, hi, hp⟩ := hP p
        refine hcA (Finset.mem_image.2 ⟨i, hi, Finset.coe_injective (hpt.image_injective ?_)⟩)
        rw [← hr, s.range_cornerPoint_tet, hmiss _ _ hp]
      exact ⟨.inl ⟨t, htr⟩, ht, hr⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨q, hq, h⟩ := hB.symm.subset ⟨i, hi, rfl⟩
      exact ⟨_, s.inr_mem_cellsIn_flip ord H.isRegion hs ⟨q, hq⟩,
        (s.range_cornerPoint_inr ord ⟨q, hq⟩).trans (hmiss _ _ h)⟩
  · have htr : t ∉ Set.range s.tet := fun ⟨p, hp⟩ => ht (hp ▸ hs p)
    exact ⟨.inl ⟨t, htr⟩, 1, fun x => by rw [renamePoint_one]; rfl⟩
  · rw [s.pointWeight_flip_of_mem_carrier ord (H.carrier_eq ▸ hm), H.weight_carrier m hm]
  · obtain ⟨i, hi, hif⟩ := hfaces f hf
    obtain ⟨q, hq, h⟩ := hB.symm.subset ⟨i, hi, rfl⟩
    rw [s.pointWeight_flip_eq ord (q := ⟨q, hq⟩) ?_, H.weight_face m hm f hf h0]
    rw [H.weight_face m hm f hf h0]
    refine h0 _ ?_
    rintro ⟨j, hj, hj'⟩
    exact hif (hpt (hj'.trans h) ▸ hj)

/-- Two recuttings with one list are isotopic if the region is in a third a cone at the vertex
named `o`, whose base consists of the given faces and each face is in a tetrahedron of `T`. -/
theorem Recut.exists_isotopy {cone : Finset (Finset (Fin n))} {X : LinkedTriangulation M}
    {start : Finset (Finset (Fin n))}
    (HT : Recut T R pt faces start T) (HX : Recut T R pt faces cone X)
    (HY : Recut T R pt faces cells Y) (HZ : Recut T R pt faces cells Z) {o : Fin n}
    (ho : ∀ c ∈ cone, o ∈ c ∧ c.erase o ∈ faces)
    (hface : ∀ f ∈ faces, ∃ c ∈ start, f ⊆ c) :
    ∃ h : I → M ≃ₜ M, Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
      Nonempty (Carrying (h 1) Y Z) ∧
      ∀ t a, h 1 (cornerPoint Y.quasiRegular t a) = cornerPoint Y.quasiRegular t a := by
  classical
  refine exists_isotopy_of_weights HY.isRegion HZ.isRegion
    ((HY.agreesOff.symm HT.isRegion).trans HZ.agreesOff) HY.injOn HZ.injOn (fun t ht => ?_)
    (fun u hu => ?_) (HZ.carrier_eq.trans HY.carrier_eq.symm) (fun m hm => ?_) HX.isRegion
    ((HX.agreesOff.symm HT.isRegion).trans HY.agreesOff) HX.injOn (v := pt o) (fun t ht => ?_)
    fun m hm h0 => ?_
  · obtain ⟨c, hc, hr⟩ := HY.exists_cell t ht
    obtain ⟨u, hu, hu'⟩ := HZ.exists_tet c hc
    exact ⟨u, hu, hu'.trans hr.symm⟩
  · obtain ⟨c, hc, hr⟩ := HZ.exists_cell u hu
    obtain ⟨t, ht, ht'⟩ := HY.exists_tet c hc
    exact ⟨t, ht, ht'.trans hr.symm⟩
  · have hmT : m ∈ T.carrier := HY.carrier_eq ▸ hm.1
    rw [HY.weight_carrier m hmT, HZ.weight_carrier m hmT]
  · obtain ⟨c, hc, hr⟩ := HX.exists_cell t ht
    exact hr.symm.subset ⟨o, (ho c hc).1, rfl⟩
  · obtain ⟨t, ht, x, rfl⟩ := HX.isRegion.exists_tetMap_eq hm
    obtain ⟨c, hc, hr⟩ := HX.exists_cell t ht
    obtain ⟨c', hc', hsub⟩ := hface _ (ho c hc).2
    obtain ⟨u, hu, hu'⟩ := HT.exists_tet c' hc'
    -- the point of `T` with the same weights
    obtain ⟨y, hy⟩ : ∃ y, pointWeight T.quasiRegular (tetMap T.quasiRegular u y) =
        pointWeight X.quasiRegular (tetMap X.quasiRegular t x) := by
      have hg : ∀ a, (x : Fin 4 → ℝ) a ≠ 0 →
          ∃ b, cornerPoint T.quasiRegular u b = cornerPoint X.quasiRegular t a := fun a ha => by
        obtain ⟨i, hi, hia⟩ := hr.subset (Set.mem_range_self a)
        refine hu'.symm.subset ⟨i, hsub (mem_erase.2 ⟨fun e => ha ?_, hi⟩), hia⟩
        rw [← pointWeight_tetMap_cornerPoint X.quasiRegular t x a, ← hia, e, h0]
      choose g hg using hg
      let y : Fin 4 → ℝ := fun b =>
        pointWeight X.quasiRegular (tetMap X.quasiRegular t x) (cornerPoint T.quasiRegular u b)
      have hy : y ∈ stdSimplex ℝ (Fin 4) := by
        refine ⟨fun b => (pointWeight_mem_Icc _ _ _).1, ?_⟩
        have hsum : ∀ b, y b = ∑ a, if cornerPoint X.quasiRegular t a =
            cornerPoint T.quasiRegular u b then (x : Fin 4 → ℝ) a else 0 := fun b =>
          pointWeight_tetMap _ _ _ _
        rw [sum_congr rfl fun b _ => hsum b, sum_comm, ← x.2.2]
        refine sum_congr rfl fun a _ => ?_
        by_cases ha : (x : Fin 4 → ℝ) a = 0
        · refine Eq.trans (sum_eq_zero fun b _ => ?_) ha.symm
          split_ifs
          exacts [ha, rfl]
        · rw [sum_eq_single (g a ha)]
          · rw [if_pos (hg a ha).symm]
            rfl
          · exact fun b _ hb => if_neg fun e =>
              hb (cornerPoint_injective _ u (e.symm.trans (hg a ha).symm))
          · exact fun h => absurd (mem_univ _) h
      refine ⟨⟨y, hy⟩, funext fun d => ?_⟩
      by_cases hd : ∃ b, cornerPoint T.quasiRegular u b = d
      · obtain ⟨b, rfl⟩ := hd
        rw [pointWeight_tetMap_cornerPoint]
        rfl
      · rw [pointWeight_tetMap_of_ne _ fun b e => hd ⟨b, e⟩, pointWeight_tetMap]
        refine (sum_eq_zero fun a _ => ?_).symm
        split_ifs with e
        · by_contra ha
          exact hd ⟨_, (hg a ha).trans e⟩
        · rfl
    -- its weights are carried by the face
    have hf : ∀ d, d ∉ pt '' ↑(c.erase o) →
        pointWeight T.quasiRegular (tetMap T.quasiRegular u y) d = 0 := fun d hd => by
      rw [hy]
      by_cases hdo : d = pt o
      · rw [hdo, h0]
      refine pointWeight_tetMap_of_ne _ (fun a e => hd ?_) x
      obtain ⟨i, hi, hia⟩ := hr.subset (Set.mem_range_self a)
      exact ⟨i, mem_erase.2 ⟨fun h => hdo (by rw [← e, ← hia, h]), hi⟩, hia.trans e⟩
    have hmR : tetMap T.quasiRegular u y ∈ R := HT.isRegion.tetMap_mem hu y
    have he : tetMap T.quasiRegular u y = tetMap X.quasiRegular t x :=
      HX.injOn hmR hm ((HX.weight_face _ hmR _ (ho c hc).2 hf).trans hy)
    rw [← he, HY.weight_face _ hmR _ (ho c hc).2 hf, HZ.weight_face _ hmR _ (ho c hc).2 hf]

end LinkedTriangulation

end SpineCalculus

end
