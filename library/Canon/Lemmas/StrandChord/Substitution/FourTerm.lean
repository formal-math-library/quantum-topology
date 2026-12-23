/-
The substitution for chords respects the four-term relations.
-/
import Canon.Lemmas.StrandChord.Substitution.Raw

/-!
# The substitution for chords and the four-term relations

Let a chord with the free end `Y` be added to a raw chord set `S`, the end `Y` lying next to the
end `Z` of a chord of `S`.  Joining the short strands at `Y` and at `Z` turns the value of the
enlarged set into that of the product of the copies on the chords of `S` and of one copy on the
other end and `Z`, which is the lower or the upper factor as `Y` is below or above `Z`.  The
four-term relation then says that the copy on a chord `P Q` commutes with the sum of the copies on
`X P` and on `X Q`.  This holds, since that sum is `a` with its second strand doubled.

* `StrandChord.substRaw_isFourTermQuad`: the values of the four diagrams satisfy the relation.
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
  {a : CompletedChordAlgebra R (Fin 2)}

/-- A gluing without turned strands of an element placed on strands with different glued strands
is the element placed on these glued strands. -/
theorem glue_pull_eq_pull {κ μ : Type*} [DecidableEq κ] [DecidableEq μ] [Fintype κ] [Fintype μ]
    {e : ι → κ} {f : κ → Option ι} (hf : ∀ k i, f k = some i ↔ e i = k) {p : κ → μ × ℕ}
    (hp : Function.Injective p) {g : μ → Option ι}
    (hg : ∀ k i, g k = some i ↔ (p (e i)).1 = k) (x : CompletedChordAlgebra R ι) :
    glue R p (fun _ => false) (pull R f x) = pull R g x := by
  have he : Function.Injective e := fun i j hij =>
    Option.some_injective _ (((hf (e j) i).mpr hij).symm.trans ((hf (e j) j).mpr rfl))
  have he' : Function.Injective fun i => (p (e i)).1 := fun i j hij =>
    Option.some_injective _ (((hg _ i).mpr hij).symm.trans ((hg _ j).mpr rfl))
  rw [glue_pull_of_injective hf hp, ← glue_self R (fun _ : μ => 0) (pull R g x),
    glue_pull_of_injective hg fun u v huv => (Prod.mk.inj huv).1]
  exact glue_congr_of_supportedOn (p := fun i => ((p (e i)).1, 0)) (q := fun i => p (e i))
    (r := fun _ => false) (r' := fun _ => false) (S := Set.univ)
    (fun u v huv => he' (Prod.mk.inj huv).1) (hp.comp he) (fun _ _ => rfl)
    (fun u _ v _ _ hlt => absurd hlt (lt_irrefl _)) (fun _ _ => rfl)
    fun _ => ChordAlgebra.mem_supportedOn_univ _

/-- Where the map that places two strands on `x` and `y` is defined. -/
theorem pairOn_eq_some_iff {x y : ι} (hxy : x ≠ y) (z : ι) (i : Fin 2) :
    pairOn x y z = some i ↔ (![x, y] : Fin 2 → ι) i = z := by
  unfold pairOn
  by_cases h1 : z = x
  · subst h1
    fin_cases i <;> simp [hxy.symm]
  · by_cases h2 : z = y
    · subst h2
      fin_cases i <;> simp [h1, hxy]
    · fin_cases i <;> simp [h1, h2, eq_comm (b := z)]

variable {S : Finset (Sym2 (ι × ℕ))} {X Y Z : ι × ℕ}

/-- The map that joins the short strand at `Y` to the one at `Z`, at the place `k`, the other
short strands keeping the place `1`. -/
def joinEnd (M : Finset (ι × ℕ)) (Y Z : ι × ℕ) (hZ : Z ∈ M) (k : ℕ)
    (z : ↥(insert Y M)) : ↥M × ℕ :=
  if h : z.1 = Y then (⟨Z, hZ⟩, k)
  else (⟨z.1, (Finset.mem_insert.mp z.2).resolve_left h⟩, 1)

/-- Joining the short strand at `Y` to the one at `Z` is one-to-one. -/
theorem joinEnd_injective {M : Finset (ι × ℕ)} (hZ : Z ∈ M) {k : ℕ} (hk : k ≠ 1) :
    Function.Injective (joinEnd M Y Z hZ k) := by
  intro u v huv
  unfold joinEnd at huv
  split_ifs at huv with hu hv hv
  · exact Subtype.ext (hu.trans hv.symm)
  · exact absurd (congrArg Prod.snd huv) hk
  · exact absurd (congrArg Prod.snd huv).symm hk
  · exact Subtype.ext (congrArg (fun w => w.1.1) huv)

/-- Joining `Y` to `Z` leaves the copies on the chords without end at `Y` in place and turns the
copy on `X Y` into the copy on `X Z`. -/
theorem glue_joinEnd (h : IsChordValue a) (hS : Raw.IsValid S) {M : Finset (ι × ℕ)}
    (hM : Raw.points S ⊆ M) (hX : X ∈ M) (hY : Y ∉ M) (hZ : Z ∈ M) (hXZ : X ≠ Z) {k : ℕ}
    (hk : k ≠ 1) :
    glue R (joinEnd M Y Z hZ k) (fun _ => false) (substProd a (insert Y M) S) =
        substProd a M S ∧
      glue R (joinEnd M Y Z hZ k) (fun _ => false) (place a (insert Y M) s(X, Y)) =
        place a M s(X, Z) := by
  constructor
  · let e : ↥M → ↥(insert Y M) := fun z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩
    have hinj : Function.Injective e := fun u v huv =>
      Subtype.ext (congrArg (Subtype.val : ↥(insert Y M) → _) huv)
    have hf : ∀ k i, Function.partialInv e k = some i ↔ e i = k := fun k i =>
      Function.Injective.isPartialInv hinj i k
    have e1 := pull_substProd h hf (φ := id) (fun _ => rfl) hS hM
    rw [Sym2.map_id, Finset.image_id] at e1
    rw [← e1, glue_pull_eq_pull hf (joinEnd_injective hZ hk) (g := some) ?_, pull_some]
    intro u v
    rw [Option.some_inj]
    have hv : joinEnd M Y Z hZ k (e v) = (v, 1) := by
      unfold joinEnd
      rw [dif_neg fun hvY : v.1 = Y => hY (hvY ▸ v.2)]
    rw [hv]
    exact eq_comm
  · have hXY : X ≠ Y := fun e => hY (e ▸ hX)
    let e : Fin 2 → ↥(insert Y M) :=
      ![⟨X, Finset.mem_insert_of_mem hX⟩, ⟨Y, Finset.mem_insert_self Y M⟩]
    have hf : ∀ w i, pairOn X Y (w : ↥(insert Y M)).1 = some i ↔ e i = w := fun w i => by
      rw [pairOn_eq_some_iff hXY]
      fin_cases i <;> simp [e, Subtype.ext_iff]
    rw [place_mk h, place_mk h]
    refine glue_pull_eq_pull hf (joinEnd_injective hZ hk) ?_ a
    intro w i
    rw [pairOn_eq_some_iff hXZ]
    have hX' : ((joinEnd M Y Z hZ k (e 0)).1 : ι × ℕ) = X := by
      unfold joinEnd
      rw [dif_neg (show (e 0).1 ≠ Y from hXY)]
      rfl
    have hY' : ((joinEnd M Y Z hZ k (e 1)).1 : ι × ℕ) = Z := by
      unfold joinEnd
      rw [dif_pos (show (e 1).1 = Y from rfl)]
    fin_cases i <;> simp [Subtype.ext_iff, hX', hY']

/-- The value of a raw chord set with a chord added, as glued from the short strands in which the
new end next to `Z` is joined to it. -/
theorem glue_joinEnd_val {M : Finset (ι × ℕ)} (hZ : Z ∈ M) (hYZ : Y.1 = Z.1) {k : ℕ}
    (hk : k ≠ 1)
    (hord : ∀ z ∈ M, z.1 = Y.1 → (Y.2 < z.2 → if k = 0 then Z.2 ≤ z.2 else Z.2 < z.2) ∧
      (z.2 < Y.2 → if k = 0 then z.2 < Z.2 else z.2 ≤ Z.2))
    (x : CompletedChordAlgebra R ↥(insert Y M)) :
    glue R (fun z : ↥M => z.1) (fun _ => false)
        (glue R (joinEnd M Y Z hZ k) (fun _ => false) x) =
      glue R (fun z : ↥(insert Y M) => z.1) (fun _ => false) x := by
  refine CompletedChordAlgebra.glue_glue R (joinEnd_injective hZ hk) Subtype.val_injective _ _
    Subtype.val_injective ?_ ?_ (fun _ => rfl) x
  · intro z
    unfold joinEnd
    split_ifs with hz
    · rw [hz]; exact hYZ
    · rfl
  · intro u v hs hlt
    rw [if_neg Bool.false_ne_true]
    unfold joinEnd
    by_cases hu : u.1 = Y <;> by_cases hv : v.1 = Y
    · rw [hu, hv] at hlt
      exact absurd hlt (lt_irrefl _)
    · rw [dif_pos hu, dif_neg hv]
      rw [hu] at hs hlt
      have hvM := (Finset.mem_insert.mp v.2).resolve_left hv
      have h1 := (hord v.1 hvM hs.symm).1 hlt
      by_cases hk0 : k = 0
      · rw [if_pos hk0] at h1
        rcases h1.eq_or_lt with heq | hlt'
        · exact Or.inr ⟨Subtype.ext (Prod.ext (hYZ.symm.trans hs) heq),
            show k < 1 by omega⟩
        · exact Or.inl hlt'
      · rw [if_neg hk0] at h1
        exact Or.inl h1
    · rw [dif_neg hu, dif_pos hv]
      rw [hv] at hs hlt
      have huM := (Finset.mem_insert.mp u.2).resolve_left hu
      have h1 := (hord u.1 huM hs).2 hlt
      by_cases hk0 : k = 0
      · rw [if_pos hk0] at h1
        exact Or.inl h1
      · rw [if_neg hk0] at h1
        rcases h1.eq_or_lt with heq | hlt'
        · exact Or.inr ⟨Subtype.ext (Prod.ext (hs.trans hYZ) heq), show 1 < k by omega⟩
        · exact Or.inl hlt'
    · rw [dif_neg hu, dif_neg hv]
      exact Or.inl hlt

/-- The short strands of the new end and of the end `Z` lie on one glued strand only as the pieces
`k` and `1`. -/
theorem snd_joinEnd (hX : X ∉ Raw.points S) (hY : Y ∉ Raw.points S) (hXY : X ≠ Y)
    (hZ : Z ∈ insert X (Raw.points S)) {k : ℕ} {u v : ↥(insert Y (insert X (Raw.points S)))}
    (hu : u.1 ∈ Raw.points S) (hv : v.1 = X ∨ v.1 = Y)
    (hs : (joinEnd _ Y Z hZ k u).1 = (joinEnd _ Y Z hZ k v).1) :
    (joinEnd _ Y Z hZ k u).2 = 1 ∧ (joinEnd _ Y Z hZ k v).2 = k := by
  unfold joinEnd at hs ⊢
  have huY : u.1 ≠ Y := fun e => hY (e ▸ hu)
  rw [dif_neg huY] at hs ⊢
  rcases hv with hv | hv
  · rw [dif_neg (show v.1 ≠ Y from fun e => hXY (hv.symm.trans e))] at hs
    exact absurd ((congrArg Subtype.val hs).trans hv) (fun e => hX (e ▸ hu))
  · rw [dif_pos hv]
    exact ⟨rfl, rfl⟩

/-- The copies on the chords of `S` and the copy on the added chord commute and are supported
away from each other. -/
theorem substRaw_insert_eq_glue (h : IsChordValue a) (hS : Raw.IsValid S) (hX : X ∉ Raw.points S)
    (hY : Y ∉ Raw.points S) (hXY : X ≠ Y) (hZ : Z ∈ insert X (Raw.points S)) (hYZ : Y.1 = Z.1)
    {k : ℕ} (hk : k ≠ 1)
    (hord : ∀ z ∈ insert X (Raw.points S), z.1 = Y.1 →
      (Y.2 < z.2 → if k = 0 then Z.2 ≤ z.2 else Z.2 < z.2) ∧
      (z.2 < Y.2 → if k = 0 then z.2 < Z.2 else z.2 ≤ Z.2)) :
    substRaw a (insert s(X, Y) S) =
        glue R (fun z : ↥(insert X (Raw.points S)) => z.1) (fun _ => false)
          (glue R (joinEnd (insert X (Raw.points S)) Y Z hZ k) (fun _ => false)
            (place a _ s(X, Y) * substProd a _ S)) ∧
      Commute (place a (insert Y (insert X (Raw.points S))) s(X, Y)) (substProd a _ S) := by
  have hv : Raw.IsValid (insert s(X, Y) S) := hS.insert hXY hX hY
  have hc : s(X, Y) ∉ S := fun hm => hX (Raw.mem_points.mpr ⟨_, hm, Sym2.mem_mk_left X Y⟩)
  have hQ : Raw.points (insert s(X, Y) S) ⊆ insert Y (insert X (Raw.points S)) := by
    rw [Raw.points_insert]
    intro z hz
    simp only [Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
    simp only [Finset.mem_insert]
    tauto
  refine ⟨?_, ?_⟩
  · rw [glue_joinEnd_val hZ hYZ hk hord, ← substProd_insert _ hc hv, glue_substProd h hv hQ]
  · refine commute_of_supportedOn_of_disjoint ?_ (supportedOn_place _ _)
      (supportedOn_substProd _ hS)
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases Sym2.mem_iff.mp hz with e | e
    · exact hX (e ▸ hz')
    · exact hY (e ▸ hz')

/-- With the new end just below `Z` the copy on `X Z` is the lower factor. -/
theorem substRaw_insert_below (h : IsChordValue a) (hS : Raw.IsValid S) (hX : X ∉ Raw.points S)
    (hY : Y ∉ Raw.points S) (hXY : X ≠ Y) (hZ : Z ∈ Raw.points S) (hYZ : Y.1 = Z.1)
    (hord : ∀ z ∈ insert X (Raw.points S), z.1 = Y.1 →
      (Y.2 < z.2 → Z.2 ≤ z.2) ∧ (z.2 < Y.2 → z.2 < Z.2)) :
    substRaw a (insert s(X, Y) S) = glue R (fun z : ↥(insert X (Raw.points S)) => z.1)
      (fun _ => false) (substProd a _ S * place a _ s(X, Z)) := by
  have hZM : Z ∈ insert X (Raw.points S) := Finset.mem_insert_of_mem hZ
  have hYM : Y ∉ insert X (Raw.points S) := by simp [hXY.symm, hY]
  have h0 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
  obtain ⟨e0, hcomm⟩ := substRaw_insert_eq_glue h hS hX hY hXY hZM hYZ h0
    (fun z hz hs => by simpa using hord z hz hs)
  obtain ⟨e1, e2⟩ := glue_joinEnd h hS (Finset.subset_insert X _) (Finset.mem_insert_self X _) hYM
    hZM (fun e => hX (e ▸ hZ)) h0
  rw [e0, hcomm.eq, glue_mul_of_supportedOn (joinEnd_injective hZM h0)
    (S := {z | z.1 ∈ Raw.points S}) (S' := {z | z.1 = X ∨ z.1 = Y}) ?_
    (supportedOn_substProd _ hS) (supportedOn_place_mk h _ X Y),
    e1, e2]
  intro u hu v hv hs
  obtain ⟨h1, h2⟩ := snd_joinEnd hX hY hXY hZM hu hv hs
  exact Or.inl (by omega)

/-- With the new end just above `Z` the copy on `X Z` is the upper factor. -/
theorem substRaw_insert_above (h : IsChordValue a) (hS : Raw.IsValid S) (hX : X ∉ Raw.points S)
    (hY : Y ∉ Raw.points S) (hXY : X ≠ Y) (hZ : Z ∈ Raw.points S) (hYZ : Y.1 = Z.1)
    (hord : ∀ z ∈ insert X (Raw.points S), z.1 = Y.1 →
      (Y.2 < z.2 → Z.2 < z.2) ∧ (z.2 < Y.2 → z.2 ≤ Z.2)) :
    substRaw a (insert s(X, Y) S) = glue R (fun z : ↥(insert X (Raw.points S)) => z.1)
      (fun _ => false) (place a _ s(X, Z) * substProd a _ S) := by
  have hZM : Z ∈ insert X (Raw.points S) := Finset.mem_insert_of_mem hZ
  have hYM : Y ∉ insert X (Raw.points S) := by simp [hXY.symm, hY]
  have h2 : (2 : ℕ) ≠ 1 := by omega
  obtain ⟨e0, -⟩ := substRaw_insert_eq_glue h hS hX hY hXY hZM hYZ h2
    (fun z hz hs => by simpa using hord z hz hs)
  obtain ⟨e1, e2⟩ := glue_joinEnd h hS (Finset.subset_insert X _) (Finset.mem_insert_self X _) hYM
    hZM (fun e => hX (e ▸ hZ)) h2
  rw [e0, glue_mul_of_supportedOn (joinEnd_injective hZM h2)
    (S := {z | z.1 = X ∨ z.1 = Y}) (S' := {z | z.1 ∈ Raw.points S}) ?_
    (supportedOn_place_mk h _ X Y) (supportedOn_substProd _ hS),
    e1, e2]
  intro v hv u hu hs
  obtain ⟨h1, h3⟩ := snd_joinEnd hX hY hXY hZM hu hv hs.symm
  exact Or.inl (by omega)

/-- **The four-term relation.**  The values of the four diagrams of a four-term relation satisfy
it. -/
theorem substRaw_isFourTermQuad (h : IsChordValue a) {T : Fin 4 → Diagram ι}
    (hT : Diagram.IsFourTermQuad T) :
    substRaw a (T 0).chords + substRaw a (T 2).chords =
      substRaw a (T 1).chords + substRaw a (T 3).chords := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPQne : P ≠ Q := fun e => hS.1 _ hPQ (Sym2.mk_isDiag_iff.mpr e)
  have hXn : X ∉ Raw.points S := fun hm => by have := hmod X hm; omega
  set M := insert X (Raw.points S) with hMdef
  have hMmod : ∀ z ∈ M, z.2 % 4 = 0 ∨ z.2 % 4 = 2 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inl hX
    · exact Or.inr (hmod z hz)
  have value : ∀ Z ∈ Raw.points S,
      substRaw a (Diagram.ofRaw (insert s(X, (Z.1, Z.2 - 1)) S)).chords =
          glue R (fun z : ↥M => z.1) (fun _ => false) (substProd a M S * place a M s(X, Z)) ∧
        substRaw a (Diagram.ofRaw (insert s(X, (Z.1, Z.2 + 1)) S)).chords =
          glue R (fun z : ↥M => z.1) (fun _ => false) (place a M s(X, Z) * substProd a M S) := by
    intro Z hZ
    have hZm := hmod Z hZ
    have hlow : (Z.1, Z.2 - 1) ∉ Raw.points S := fun hm => by
      have := hmod _ hm; simp only at this; omega
    have hhigh : (Z.1, Z.2 + 1) ∉ Raw.points S := fun hm => by
      have := hmod _ hm; simp only at this; omega
    have h1 : X ≠ (Z.1, Z.2 - 1) := fun e => by
      have := congrArg Prod.snd e; simp only at this; omega
    have h2 : X ≠ (Z.1, Z.2 + 1) := fun e => by
      have := congrArg Prod.snd e; simp only at this; omega
    constructor
    · rw [substRaw_ofRaw h (hS.insert h1 hXn hlow)]
      exact substRaw_insert_below h hS hXn hlow h1 hZ rfl fun z hz _ => by
        have := hMmod z hz
        constructor <;> intro hlt <;> simp only at hlt <;> omega
    · rw [substRaw_ofRaw h (hS.insert h2 hXn hhigh)]
      exact substRaw_insert_above h hS hXn hhigh h2 hZ rfl fun z hz _ => by
        have := hMmod z hz
        constructor <;> intro hlt <;> simp only at hlt <;> omega
  show substRaw a (Diagram.ofRaw (insert s(X, (P.1, P.2 - 1)) S)).chords +
      substRaw a (Diagram.ofRaw (insert s(X, (Q.1, Q.2 - 1)) S)).chords =
    substRaw a (Diagram.ofRaw (insert s(X, (P.1, P.2 + 1)) S)).chords +
      substRaw a (Diagram.ofRaw (insert s(X, (Q.1, Q.2 + 1)) S)).chords
  rw [(value P hP).1, (value Q hQ).1, (value P hP).2, (value Q hQ).2, ← map_add, ← map_add,
    ← mul_add, ← add_mul]
  congr 1
  have hXM : X ∈ M := Finset.mem_insert_self _ _
  set g : ↥M → Option (Fin 2) := fun z =>
    if z.1 = X then some 0 else if z.1 = P ∨ z.1 = Q then some 1 else none with hg
  have hsum : place a M s(X, P) + place a M s(X, Q) = pull R g a := by
    rw [h.pull_eq_sum g]
    have f0 : (Finset.univ.filter fun z : ↥M => g z = some 0) = {⟨X, hXM⟩} := by
      ext z
      by_cases h1 : z.1 = X
      · simp [hg, h1, Subtype.ext_iff]
      · by_cases h2 : z.1 = P ∨ z.1 = Q <;> simp [hg, h1, Subtype.ext_iff]
    have f1 : (Finset.univ.filter fun z : ↥M => g z = some 1) =
        {⟨P, Finset.mem_insert_of_mem hP⟩, ⟨Q, Finset.mem_insert_of_mem hQ⟩} := by
      ext z
      by_cases h1 : z.1 = X
      · have hne : X ≠ P ∧ X ≠ Q := ⟨fun e => hXn (e ▸ hP), fun e => hXn (e ▸ hQ)⟩
        simp [hg, h1, Subtype.ext_iff, hne.1, hne.2]
      · by_cases h2 : z.1 = P ∨ z.1 = Q
        · simp [hg, h1, h2, Subtype.ext_iff]
        · simp [hg, h1, Subtype.ext_iff]
          tauto
    rw [f0, f1, Finset.sum_singleton, Finset.sum_pair (fun e => hPQne (congrArg Subtype.val e)),
      place_mk h, place_mk h]
    have hval : ∀ (u v : ↥M), pairOn u v = fun z : ↥M => pairOn u.1 v.1 z.1 := fun u v => by
      funext z
      unfold pairOn
      simp only [Subtype.ext_iff]
    rw [hval, hval]
  rw [hsum]
  have hS' : S = insert s(P, Q) (S.erase s(P, Q)) := (Finset.insert_erase hPQ).symm
  have hv' : Raw.IsValid (insert s(P, Q) (S.erase s(P, Q))) := hS' ▸ hS
  rw [hS', substProd_insert M (Finset.notMem_erase _ _) hv']
  have he : Raw.IsValid (S.erase s(P, Q)) := hS.subset (Finset.erase_subset _ _)
  refine Commute.eq (Commute.mul_left ?_ ?_)
  · rw [place_mk h]
    refine (commute_pull_pull_of_fibre R g _ 1 (fun z hz => ?_) a a).symm
    unfold pairOn at hz
    have hz' : z.1 = P ∨ z.1 = Q := by
      split_ifs at hz with h1 h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd rfl hz
    have hzX : z.1 ≠ X := fun e => by
      rcases hz' with h1 | h1
      · exact hXn (e ▸ h1 ▸ hP)
      · exact hXn (e ▸ h1 ▸ hQ)
    simp [hg, hzX, hz']
  · refine commute_of_supportedOn_of_disjoint ?_ (supportedOn_substProd M he)
      (supportedOn_pull g a)
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨d, hd, hzd⟩ := Raw.mem_points.mp hz
    obtain ⟨hdne, hdS⟩ := Finset.mem_erase.mp hd
    refine hz' ?_
    have hzX : z.1 ≠ X := fun e => hXn (e ▸ Raw.mem_points.mpr ⟨d, hdS, hzd⟩)
    have hzPQ : ¬(z.1 = P ∨ z.1 = Q) := fun e => hdne <| by
      rcases e with e | e
      · exact hS.eq_of_mem hdS hPQ hzd (e ▸ Sym2.mem_mk_left P Q)
      · exact hS.eq_of_mem hdS hPQ hzd (e ▸ Sym2.mem_mk_right P Q)
    simp [hg, hzX, hzPQ]

end StrandChord
