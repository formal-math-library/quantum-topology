/-
The first move when an edge is starred.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Add
import Canon.Lemmas.SpineCalculus.Moves.EdgeStarring.Stages

/-!
# The first move when an edge is starred

The tetrahedra around an edge are found by the numbers of their vertices. A 1–4 move at the last
of them leads to the first stage. The weights of the middle of the edge, and of every point
without weight at an end, stay.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_firstState`: the state after the first move.
* `SpineCalculus.LinkedTriangulation.Recut.pointWeight_of_end`: weights at points without weight
  at an end.
* `SpineCalculus.LinkedTriangulation.mem_carrier_of_pointWeight`: points of a link edge.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.EdgeStar
  SpineCalculus.EdgeStarring SpineCalculus.Flip

namespace SpineCalculus

/-- A point with coordinates at two corners of a tetrahedron has weight nowhere else. -/
theorem pointWeight_tetMap_of_pair {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsQuasiRegular) {t : T.Tet} {i j : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (hx : ∀ k, k ≠ i → k ≠ j → (x : Fin 4 → ℝ) k = 0) {c : M} (hi : c ≠ cornerPoint hT t i)
    (hj : c ≠ cornerPoint hT t j) : pointWeight hT (tetMap hT t x) c = 0 := by
  by_cases h : ∃ k, cornerPoint hT t k = c
  · obtain ⟨k, rfl⟩ := h
    rw [pointWeight_tetMap_cornerPoint]
    exact hx k (fun e => hi (congrArg _ e)) fun e => hj (congrArg _ e)
  · exact pointWeight_tetMap_of_ne hT (fun k e => h ⟨k, e⟩) x

namespace EdgeStarring

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
  (φ₀ : T.Tet × Perm (Fin 4)) (m : M)

/-- The vertices of a tetrahedron of the ring by their numbers. -/
theorem range_cornerPoint_flagAt (i : ℕ) :
    Set.range (cornerPoint hT (flagAt φ₀ i).1) = numberedVertex hT φ₀ m ''
      ↑({0, 1, i % ringLength φ₀ + 3, (i + 1) % ringLength φ₀ + 3} : Finset ℕ) := by
  rw [← (flagAt φ₀ i).2.surjective.range_comp, show cornerPoint hT (flagAt φ₀ i).1 ∘
    (flagAt φ₀ i).2 = _ from funext (cornerPoint_flagAt_cases hT φ₀ i)]
  simp only [Matrix.range_cons, Matrix.range_empty, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton, Set.singleton_union, Set.union_empty, numberedVertex,
    ringVertex_congr hT φ₀ (Nat.mod_modEq _ _)]

/-- Four numbers up to the last are the numbers of a set of names. -/
theorem exists_toNat_eq {n x y z w : ℕ} (hx : x ≤ n + 2) (hy : y ≤ n + 2) (hz : z ≤ n + 2)
    (hw : w ≤ n + 2) : ∃ c : Finset (Fin (n + 3)), toNat c = {x, y, z, w} :=
  ⟨{vert n x, vert n y, vert n z, vert n w}, by simp [toNat, val_vert, hx, hy, hz, hw]⟩

/-- Every tetrahedron of the ring has a set of names of the ring as vertices. -/
theorem exists_ringCell {t : T.Tet} (ht : t ∈ ringTets φ₀) :
    ∃ c ∈ ringCells (ringLength φ₀),
      Set.range (cornerPoint hT t) = ringName hT φ₀ m '' ↑c := by
  obtain ⟨i, rfl⟩ := ht
  simp only [image_ringName, range_cornerPoint_flagAt hT φ₀ m i, ringCells, mem_quadCells]
  set n := ringLength φ₀ with hn
  have hlt : i % n < n := Nat.mod_lt _ (period_pos φ₀)
  rw [← Nat.mod_add_mod i n 1]
  rcases Nat.lt_or_ge (i % n + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    obtain ⟨c, hc⟩ := exists_toNat_eq (n := n) (x := 0) (y := 1) (z := i % n + 3)
      (w := i % n + 1 + 3) (by omega) (by omega) (by omega) (by omega)
    refine ⟨c, ⟨_, _, _, _, ?_, hc⟩, by rw [hc]⟩
    simp only [RingQuad]
    exact ⟨trivial, trivial, Or.inr ⟨by omega, by omega, trivial⟩⟩
  · obtain ⟨c, hc⟩ := exists_toNat_eq (n := n) (x := 0) (y := 1) (z := 3)
      (w := n + 2) (by omega) (by omega) (by omega) (by omega)
    refine ⟨c, ⟨_, _, _, _, ?_, hc⟩, ?_⟩
    · simp [RingQuad]
    · rw [hc, show i % n + 1 = n by omega, Nat.mod_self, show i % n + 3 = n + 2 by omega,
        Finset.pair_comm]

/-- Every set of names of the ring is that of a tetrahedron of the ring. -/
theorem exists_ringTet {c : Finset (Fin (ringLength φ₀ + 3))}
    (hc : c ∈ ringCells (ringLength φ₀)) :
    ∃ t ∈ ringTets φ₀, Set.range (cornerPoint hT t) = ringName hT φ₀ m '' ↑c := by
  obtain ⟨x, y, z, w, ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨hz, hz', rfl⟩⟩, hu⟩ := mem_quadCells.1 hc
  · refine ⟨_, mem_ringTets φ₀ (ringLength φ₀ - 1), ?_⟩
    have := period_pos φ₀
    rw [image_ringName, hu, range_cornerPoint_flagAt hT φ₀ m, Nat.mod_eq_of_lt (by omega),
      Nat.sub_add_cancel this, Nat.mod_self,
      show ringLength φ₀ - 1 + 3 = ringLength φ₀ + 2 by omega,
      Finset.pair_comm]
  · refine ⟨_, mem_ringTets φ₀ (z - 3), ?_⟩
    rw [image_ringName, hu, range_cornerPoint_flagAt hT φ₀ m, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), show z - 3 + 1 + 3 = z + 1 by omega,
      show z - 3 + 3 = z by omega]

/-- A point of the star has weight at named vertices only. -/
theorem pointWeight_eq_zero_of_notMem_range {q c : M} (hq : q ∈ ringSet hT φ₀)
    (hc : c ∉ Set.range (ringName hT φ₀ m)) : pointWeight hT q c = 0 := by
  obtain ⟨t, ht, x, rfl⟩ := (isRegion_ringSet hT φ₀).exists_tetMap_eq hq
  rw [cellsIn_ringSet] at ht
  obtain ⟨d, -, hd⟩ := exists_ringCell hT φ₀ m ht
  exact pointWeight_tetMap_of_ne hT
    (fun a e => hc (Set.image_subset_range _ _ (hd.subset ⟨a, e⟩))) x

end EdgeStarring

namespace LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X T Z : LinkedTriangulation M}
  {φ₀ : X.tri.Tet × Perm (Fin 4)} {m : M}

/-- A recutting keeps the weights of a point of the star without weight at an end, if it has
them in the triangulation recut. -/
theorem Recut.pointWeight_of_end {faces cells : Finset (Finset (Fin (ringLength φ₀ + 3)))}
    (H : Recut T (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m) faces cells Z)
    (hf : endFaces (ringLength φ₀) ⊆ faces) {q : M} (hq : q ∈ ringSet X.quasiRegular φ₀)
    (hT : pointWeight T.quasiRegular q = pointWeight X.quasiRegular q)
    (h0 : pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0)) = 0 ∨
      pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1)) = 0) :
    pointWeight Z.quasiRegular q = pointWeight X.quasiRegular q := by
  have key : ∀ i, Finset.univ.erase i ∈ faces →
      pointWeight X.quasiRegular q (ringName X.quasiRegular φ₀ m i) = 0 →
        pointWeight Z.quasiRegular q = pointWeight X.quasiRegular q := fun i hi h => by
    rw [← hT]
    refine H.weight_face q hq _ hi fun c hc => ?_
    rw [hT]
    by_cases hc' : c ∈ Set.range (ringName X.quasiRegular φ₀ m)
    · obtain ⟨j, rfl⟩ := hc'
      obtain rfl : j = i := by_contra fun e => hc ⟨j, by simp [e], rfl⟩
      exact h
    · exact pointWeight_eq_zero_of_notMem_range X.quasiRegular φ₀ m hq hc'
  rcases h0 with h | h
  · exact key (vert _ 0) (hf (by simp [endFaces]))
      (by rwa [ringName_vert _ _ _ (by omega)])
  · exact key (vert _ 1) (hf (by simp [endFaces]))
      (by rwa [ringName_vert _ _ _ (by omega)])

/-- The middle of the edge keeps its weights in a recutting of the triangulation before. -/
theorem Recut.pointWeight_middle {cells : Finset (Finset (Fin (ringLength φ₀ + 3)))}
    (H : Recut X (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m)
      (keptFaces (ringLength φ₀)) cells Z) :
    pointWeight Z.quasiRegular
        (flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide))) =
      pointWeight X.quasiRegular
        (flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide))) := by
  refine H.weight_face _ (flagPoint_mem_ringSet X.quasiRegular φ₀ 0 _) _
    (Finset.mem_insert_self _ _) fun c hc => ?_
  refine pointWeight_tetMap_of_pair X.quasiRegular (i := φ₀.2 0) (j := φ₀.2 1)
    (fun k hk hk' => ?_) ?_ ?_
  · by_contra h
    rcases (edgeMiddle_ne_zero_iff (show (0 : Fin 4) ≠ 1 by decide) _).1 h with e | e
    exacts [hk (Equiv.symm_apply_eq _ |>.1 e), hk' (Equiv.symm_apply_eq _ |>.1 e)]
  · rintro rfl
    exact hc ⟨vert _ 0, by simp, ringName_vert _ _ _ (by omega)⟩
  · rintro rfl
    exact hc ⟨vert _ 1, by simp, ringName_vert _ _ _ (by omega)⟩

/-- A point of the star with weight at the ends only is in the link, if the edge is a link
edge. -/
theorem mem_carrier_of_pointWeight (he : edgeOf X.tri φ₀.1 (φ₀.2 0) (φ₀.2 1) ∈ X.linkEdges)
    {q : M} (hq : q ∈ ringSet X.quasiRegular φ₀)
    (h : ∀ c, c ≠ cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0) →
      c ≠ cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1) → pointWeight X.quasiRegular q c = 0) :
    q ∈ X.carrier := by
  obtain ⟨i, x, rfl⟩ := exists_flagPoint_eq X.quasiRegular φ₀ hq
  have hne : (0 : Fin 4) ≠ 1 := by decide
  refine Set.mem_biUnion (edgeOf_flagAt φ₀ i ▸ he) ?_
  rw [edgeSet_edgeOf X.quasiRegular.1 ((flagAt φ₀ i).2.injective.ne hne)]
  refine ⟨renamePoint (flagAt φ₀ i).2 x, fun k h0 h1 => ?_, rfl⟩
  obtain ⟨k, rfl⟩ := (flagAt φ₀ i).2.surjective k
  show x.1 ((flagAt φ₀ i).2.symm ((flagAt φ₀ i).2 k)) = 0
  rw [Equiv.symm_apply_apply, ← pointWeight_flagPoint X.quasiRegular φ₀ i x k]
  exact h _ ((injective_vertices X.quasiRegular φ₀ i).ne fun e => h0 (congrArg _ e))
    ((injective_vertices X.quasiRegular φ₀ i).ne fun e => h1 (congrArg _ e))

variable [T2Space M]

/-- A 1–4 move at a tetrahedron of the ring leads to the first stage; its new vertex is no old
one. -/
theorem exists_firstState (hn : 3 ≤ ringLength φ₀)
    (hinj : Set.InjOn (ringVertex X.quasiRegular φ₀) (Set.Iio (ringLength φ₀))) :
    ∃ (t : X.tri.Tet) (π : Perm (Fin 4)),
      (∀ u a, cornerPoint X.quasiRegular u a ≠ (X.centreSite t π).centre) ∧
        Recut X (ringSet X.quasiRegular φ₀)
          (ringName X.quasiRegular φ₀ (X.centreSite t π).centre) (keptFaces (ringLength φ₀))
          (stageCells (ringLength φ₀) 0) ((X.centreSite t π).flip fun _ => 1) := by
  classical
  set n := ringLength φ₀ with hndef
  set t := (flagAt φ₀ (n - 1)).1 with htdef
  set m := point X.tri X.quasiRegular.1 t stdSimplex.barycenter
  have hm : ∀ u a, cornerPoint X.quasiRegular u a ≠ m := fun u a h => by
    obtain ⟨b, hb⟩ := exists_ne a
    refine FlipSite.centre_notMem_edgeSet t (edgeOf X.tri u a b) ?_
    show m ∈ _
    rw [← h, cornerPoint_mem_edgeSet_iff, edgeEnds_edgeOf _ hb.symm]
    exact Sym2.mem_mk_left _ _
  have hpt := ringName_injective hm hinj
  have hrange : Set.range (cornerPoint X.quasiRegular t) =
      ringName X.quasiRegular φ₀ m '' ↑(nameSet (firstNames n) 0) := by
    rw [image_ringName, (toNat_nameSet_first hn).1, htdef,
      range_cornerPoint_flagAt X.quasiRegular φ₀ m, ← hndef, Nat.mod_eq_of_lt (by omega),
      Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.mod_self,
      show n - 1 + 3 = n + 2 by omega, Finset.pair_comm]
  obtain ⟨π, hπ⟩ := exists_order hrange
  refine ⟨t, π, hm, ?_⟩
  set s := X.centreSite t π
  have hname : ∀ v, s.nameVertex v = ringName X.quasiRegular φ₀ m (firstNames n v) := fun v => by
    by_cases hv : v = 0
    · subst hv
      rw [s.nameVertex_of_forall_eq (fun p => Finset.mem_singleton.1 p.2) centrePole,
        show firstNames n 0 = vert n 2 from rfl, ringName_vert _ _ _ (by omega)]
      rfl
    · rw [← s.cornerPoint_place (p := centrePole) (Ne.symm hv)]
      exact (hπ _).trans (by rw [name_place _ hv])
  have himage : ∀ D : Finset (Fin 5),
      s.nameVertex '' ↑D = ringName X.quasiRegular φ₀ m '' ↑(D.image (firstNames n)) := fun D => by
    rw [coe_image, Set.image_image]
    exact Set.image_congr fun v _ => hname v
  have H : Recut X (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m) (keptFaces n)
      (ringCells n) X :=
    Recut.refl (isRegion_ringSet _ φ₀) (injOn_pointWeight_ringSet _ hn hinj)
      (fun u hu => exists_ringCell _ φ₀ m (cellsIn_ringSet X.quasiRegular φ₀ ▸ hu))
      fun c hc => by
        rw [cellsIn_ringSet]
        exact exists_ringTet _ φ₀ m hc
  rw [← flipCells_first hn]
  refine H.flip hpt s _ (fun _ => ?_) (himage _) (himage _)
    (fun c hc _ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_singleton_self 0),
      two_notMem_of_mem_ringCells hn hc⟩) fun f hf => ?_
  · rw [cellsIn_ringSet]
    exact mem_ringTets φ₀ _
  · simp only [keptFaces, endFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨_, Finset.mem_image_of_mem _ (show (3 : Fin 5) ∈ centreNameᶜ by decide), ?_⟩
      simp [firstNames, Fin.ext_iff, vert]
      omega
    · exact ⟨_, Finset.mem_image_of_mem _ (show (1 : Fin 5) ∈ centreNameᶜ by decide),
        by simp [firstNames]⟩
    · exact ⟨_, Finset.mem_image_of_mem _ (show (2 : Fin 5) ∈ centreNameᶜ by decide),
        by simp [firstNames]⟩

end LinkedTriangulation

end SpineCalculus

end
