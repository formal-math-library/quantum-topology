import Canon.Topology.CubeComplex
import Canon.Lemmas.Topology.CubeComplex.Edge
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.SuccPredOrder
import Mathlib.Topology.Constructions

/-!
# The cube as a cube complex

The cube `[0,1]ᴺ` is a cube complex whose cubes are its faces: a face is given by its free
coordinates, in increasing order, and by the values of the others.
-/

noncomputable section

namespace CubeComplex.StandardCube

open scoped Classical

variable (N : ℕ)

/-- A face of dimension `n` of the cube `[0,1]ᴺ`. -/
@[ext]
structure Face (n : ℕ) where
  /-- The free coordinates. -/
  free : Fin n ↪o Fin N
  /-- The values of the other coordinates. -/
  value : Fin N → Bool
  /-- The value recorded at a free coordinate is `false`. -/
  value_free : ∀ i, value (free i) = false

variable {N}

/-- The position in the cube of a point of a face. -/
def Face.point {n : ℕ} (e : Face N n) (x : Cube n) (j : Fin N) : unitInterval :=
  if h : ∃ i, e.free i = j then x h.choose else endPoint (e.value j)

/-- A free coordinate of a point of a face. -/
theorem Face.point_free {n : ℕ} (e : Face N n) (x : Cube n) (i : Fin n) :
    e.point x (e.free i) = x i := by
  have h : ∃ i', e.free i' = e.free i := ⟨i, rfl⟩
  rw [Face.point, dif_pos h, e.free.injective h.choose_spec]

/-- A fixed coordinate of a point of a face. -/
theorem Face.point_fixed {n : ℕ} (e : Face N n) (x : Cube n) {j : Fin N}
    (h : ∀ i, e.free i ≠ j) : e.point x j = endPoint (e.value j) :=
  dif_neg fun ⟨i, hi⟩ => h i hi

/-- The inclusion of a face as a continuous map. -/
def Face.inclusion {n : ℕ} (e : Face N n) : C(Cube n, Cube N) :=
  ⟨fun x => e.point x, continuous_pi fun j => by
    by_cases h : ∃ i, e.free i = j
    · obtain ⟨i, rfl⟩ := h
      simpa only [e.point_free] using continuous_apply i
    · push Not at h
      simpa only [e.point_fixed _ h] using continuous_const⟩

/-- An interior value is not an end value. -/
theorem ne_endPoint {n : ℕ} {x : Cube n} (h : IsInterior x) (i : Fin n) (b : Bool) :
    x i ≠ endPoint b := fun hx => by
  have := h i
  rw [hx] at this
  cases b <;> simp [endPoint] at this

/-- The end values are distinct. -/
theorem endPoint_injective : Function.Injective endPoint := by
  intro a b h
  have := congrArg Subtype.val h
  cases a <;> cases b <;> simp [endPoint] at this ⊢

/-- The free coordinates of an interior point are those that are not end values. -/
theorem Face.range_free {n : ℕ} (e : Face N n) {x : Cube n} (hx : IsInterior x) :
    Set.range e.free = {j | ∀ b, e.point x j ≠ endPoint b} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩ b
    rw [e.point_free]
    exact ne_endPoint hx i b
  · intro h
    by_contra hj
    exact h (e.value j) (e.point_fixed x fun i hi => hj ⟨i, hi⟩)

/-- Two faces with an interior point in common coincide. -/
theorem Face.eq_of_point_eq {n m : ℕ} {e : Face N n} {f : Face N m} {x : Cube n} {y : Cube m}
    (hx : IsInterior x) (hy : IsInterior y) (h : e.point x = f.point y) :
    (⟨n, e, x⟩ : Σ k, Face N k × Cube k) = ⟨m, f, y⟩ := by
  have hr : Set.range e.free = Set.range f.free := by
    rw [e.range_free hx, f.range_free hy, h]
  have hn : n = m := by
    have h1 : ∀ {k : ℕ} (g : Fin k ↪o Fin N), (Set.range g).ncard = k := fun g => by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ g.injective, Set.ncard_univ,
        Nat.card_fin]
    rw [← h1 e.free, hr, h1]
  subst hn
  have hfree : e.free = f.free := OrderEmbedding.range_inj.1 hr
  have hef : e = f := by
    refine Face.ext hfree (funext fun j => ?_)
    by_cases hj : ∃ i, e.free i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.value_free, hfree, f.value_free]
    · push Not at hj
      refine endPoint_injective ?_
      rw [← e.point_fixed x hj, h, f.point_fixed y (hfree ▸ hj)]
  subst hef
  have hxy : x = y := funext fun i => by rw [← e.point_free x i, h, e.point_free]
  rw [hxy]

/-- The cube complex of the faces of the cube `[0,1]ᴺ`. -/
def complex (N : ℕ) : CubeComplex (Cube N) where
  cell := Face N
  map e := e.inclusion
  exists_face {n} e i b := by
    refine ⟨⟨(Fin.succAboveOrderEmb i).trans e.free, Function.update e.value (e.free i) b,
      fun k => ?_⟩, ⟨1, fun _ => false⟩, fun x => funext fun j => ?_⟩
    · have hne : e.free (i.succAbove k) ≠ e.free i :=
        fun hh => i.succAbove_ne k (e.free.injective hh)
      simp [RelEmbedding.trans_apply, hne, e.value_free]
    · change e.point _ j = Face.point _ (fun k => x k) j
      by_cases hj : ∃ k, e.free k = j
      · obtain ⟨k, rfl⟩ := hj
        rw [e.point_free]
        rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
        · rw [Face.point_fixed]
          · simp [faceInclusion, Fin.insertNth_apply_same]
          · intro l hl
            exact k.succAbove_ne l (e.free.injective hl)
        · refine (Eq.trans ?_ (Face.point_free _ _ l).symm)
          simp [faceInclusion]
      · push Not at hj
        rw [e.point_fixed _ hj, Face.point_fixed]
        · simp [Ne.symm (hj i)]
        · exact fun l => hj _
  existsUnique_interior z := by
    set s : Finset (Fin N) := Finset.univ.filter fun j => ∀ b, z j ≠ endPoint b with hs
    let ι : Fin s.card ↪o Fin N := s.orderEmbOfFin rfl
    have hι : ∀ i, ∀ b, z (ι i) ≠ endPoint b := fun i =>
      (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl i)).2
    let e : Face N s.card :=
      ⟨ι, fun j => decide (z j = endPoint true), fun i => decide_eq_false (hι i true)⟩
    have hx : IsInterior fun i => z (ι i) := fun i =>
      ⟨unitInterval.pos_iff_ne_zero.2 (hι i false), unitInterval.lt_one_iff_ne_one.2 (hι i true)⟩
    have hz : e.point (fun i => z (ι i)) = z := funext fun j => by
      by_cases hj : ∃ i, e.free i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.point_free]
      · push Not at hj
        rw [e.point_fixed _ hj]
        have hjs : j ∉ s := fun hjs => by
          obtain ⟨i, hi⟩ : j ∈ Set.range ι := by rw [Finset.range_orderEmbOfFin]; exact hjs
          exact hj i hi
        rw [hs, Finset.mem_filter] at hjs
        push Not at hjs
        obtain ⟨b, hb⟩ := hjs (Finset.mem_univ j)
        rw [hb]
        refine congrArg endPoint ?_
        change decide (z j = endPoint true) = b
        cases b <;> simp [hb, endPoint_injective.eq_iff]
    refine ⟨⟨_, e, fun i => z (ι i)⟩, ⟨hx, hz⟩, ?_⟩
    rintro ⟨m, f, y⟩ ⟨hy, hyz⟩
    exact Face.eq_of_point_eq hy hx (hyz.trans hz.symm)
  isClosed_of_preimage t h := by
    let top : Face N N := ⟨(OrderIso.refl (Fin N)).toOrderEmbedding, fun _ => false, fun _ => rfl⟩
    have hid : ∀ x : Cube N, top.inclusion x = x := fun x => funext fun j => top.point_free x j
    have := h N top
    simpa [Set.preimage, hid] using this
  finiteDimensional := ⟨N, fun n hn => ⟨fun e => by
    have := Fintype.card_le_of_injective _ e.free.injective
    simp only [Fintype.card_fin] at this
    omega⟩⟩

/-- The coordinate `j` as the free coordinate of an edge. -/
def single (j : Fin N) : Fin 1 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun _ => j) fun a b h => absurd h (by
    rw [Subsingleton.elim a b]
    exact lt_irrefl b)

/-- The value of `single`. -/
@[simp]
theorem single_apply (j : Fin N) (i : Fin 1) : single j i = j :=
  rfl

/-- The end at the vertex `w` in direction `j`. -/
def endOf (w : Fin N → Bool) (j : Fin N) : (complex N).End :=
  (⟨single j, Function.update w j false, fun _ => by simp⟩, w j)

/-- The direction of an end. -/
def direction (a : (complex N).End) : Fin N :=
  a.1.free 0

/-- The vertex of an end. -/
def vertex (a : (complex N).End) : Fin N → Bool :=
  Function.update a.1.value (a.1.free 0) a.2

/-- The direction of `endOf`. -/
theorem direction_endOf (w : Fin N → Bool) (j : Fin N) : direction (endOf w j) = j :=
  rfl

/-- The vertex of `endOf`. -/
theorem vertex_endOf (w : Fin N → Bool) (j : Fin N) : vertex (endOf w j) = w := by
  funext k
  by_cases h : k = j <;> simp [vertex, endOf, h]

/-- An end is the end at its vertex in its direction. -/
theorem endOf_vertex (a : (complex N).End) : endOf (vertex a) (direction a) = a := by
  obtain ⟨e, b⟩ := a
  refine Prod.ext (Face.ext ?_ ?_) (by simp [endOf, vertex, direction])
  · ext i
    simp [endOf, direction, Fin.fin_one_eq_zero i]
  · funext k
    by_cases h : k = e.free 0
    · subst h
      simp [endOf, vertex, direction, e.value_free]
    · simp [endOf, vertex, direction, h]

/-- The vertex of the cube that a corner of a face is. -/
def cornerVertex {n : ℕ} (e : Face N n) (c : Fin n → Bool) (j : Fin N) : Bool :=
  if h : ∃ i, e.free i = j then c h.choose else e.value j

/-- A free coordinate of a corner of a face. -/
theorem cornerVertex_free {n : ℕ} (e : Face N n) (c : Fin n → Bool) (i : Fin n) :
    cornerVertex e c (e.free i) = c i := by
  have h : ∃ i', e.free i' = e.free i := ⟨i, rfl⟩
  rw [cornerVertex, dif_pos h, e.free.injective h.choose_spec]

/-- A fixed coordinate of a corner of a face. -/
theorem cornerVertex_fixed {n : ℕ} (e : Face N n) (c : Fin n → Bool) {j : Fin N}
    (h : ∀ i, e.free i ≠ j) : cornerVertex e c j = e.value j :=
  dif_neg fun ⟨i, hi⟩ => h i hi

/-- The sides of a face at a corner are the ends at that vertex in the free directions. -/
theorem isEdgeAt_iff {n : ℕ} (e : Face N n) (c : Fin n → Bool) (i : Fin n)
    (a : (complex N).End) :
    (complex N).IsEdgeAt e c i a ↔ a = endOf (cornerVertex e c) (e.free i) := by
  have h : (complex N).IsEdgeAt e c i (endOf (cornerVertex e c) (e.free i)) := by
    intro t
    refine funext fun j => ?_
    simp only [complex, Face.inclusion, ContinuousMap.coe_mk]
    by_cases hji : j = e.free i
    · subst hji
      rw [e.point_free]
      refine Eq.trans ?_
        (Face.point_free (endOf (cornerVertex e c) (e.free i)).1 _ 0).symm
      simp [endOf, cornerVertex_free]
    · rw [Face.point_fixed (endOf (cornerVertex e c) (e.free i)).1 _ fun k => Ne.symm hji]
      change _ = endPoint (Function.update (cornerVertex e c) (e.free i) false j)
      rw [Function.update_of_ne hji]
      by_cases hj : ∃ k, e.free k = j
      · obtain ⟨k, rfl⟩ := hj
        have hki : k ≠ i := fun hk => hji (hk ▸ rfl)
        rw [e.point_free, cornerVertex_free, Function.update_of_ne hki]
        rfl
      · push Not at hj
        rw [e.point_fixed _ hj, cornerVertex_fixed e c hj]
  exact ⟨fun ha => IsEdgeAt.unique _ ha h, fun ha => ha ▸ h⟩

/-- Two ends have one origin exactly when they have one vertex. -/
theorem origin_eq_iff (a b : (complex N).End) :
    End.origin a = End.origin b ↔ vertex a = vertex b := by
  have key : ∀ a : (complex N).End, End.origin a = fun j => endPoint (vertex a j) := by
    intro a
    refine funext fun j => ?_
    simp only [End.origin, complex, Face.inclusion, ContinuousMap.coe_mk]
    by_cases hj : j = a.1.free 0
    · subst hj
      rw [a.1.point_free]
      simp [vertex]
    · rw [a.1.point_fixed _ fun k => by rw [Fin.fin_one_eq_zero k]; exact Ne.symm hj]
      simp [vertex, hj]
  rw [key, key]
  exact ⟨fun h => funext fun j => endPoint_injective (congrFun h j), fun h => by rw [h]⟩

end CubeComplex.StandardCube

end
