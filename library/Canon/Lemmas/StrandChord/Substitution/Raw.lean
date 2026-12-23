/-
Substituting an element on two strands for the chords of a raw chord set.
-/
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.Substitution.Value

/-!
# Substitution in raw chord sets

Let `S` be a raw chord set.  Each of its end points becomes a short strand, on the two short
strands of every chord a copy of the element `a` is placed, and the short strands are joined to
the strands of `S` in the order of the heights of the end points: this is
`StrandChord.substRaw a S`.

* `StrandChord.glue_substProd`: further short strands without chords change nothing.
* `StrandChord.substRaw_image`, `StrandChord.substRaw_ofRaw`: only the strands and the order of
  the end points on each strand matter.
* `StrandChord.substRaw_union`: a raw chord set above another one gives the product of the values.
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The element `a` on the short strands at the two ends of a chord, among the short strands at
the points of `Q`. -/
def place (a : CompletedChordAlgebra R (Fin 2)) (Q : Finset (ι × ℕ)) (c : Sym2 (ι × ℕ)) :
    CompletedChordAlgebra R ↥Q :=
  pull R (fun z : ↥Q => pairOn c.out.1 c.out.2 z.1) a

/-- The product of the copies of `a` on the chords of a raw chord set, among the short strands at
the points of `Q`. -/
def substProd (a : CompletedChordAlgebra R (Fin 2)) (Q : Finset (ι × ℕ))
    (S : Finset (Sym2 (ι × ℕ))) : CompletedChordAlgebra R ↥Q :=
  (S.toList.map (place a Q)).prod

/-- The element `a` put in the place of every chord of a raw chord set. -/
def substRaw (a : CompletedChordAlgebra R (Fin 2)) (S : Finset (Sym2 (ι × ℕ))) :
    CompletedChordAlgebra R ι :=
  glue R (fun z : ↥(Raw.points S) => z.1) (fun _ => false) (substProd a (Raw.points S) S)

variable {a : CompletedChordAlgebra R (Fin 2)}

/-- The copy of `a` on a chord with named ends. -/
theorem place_mk (h : IsChordValue a) (Q : Finset (ι × ℕ)) (x y : ι × ℕ) :
    place a Q s(x, y) = pull R (fun z : ↥Q => pairOn x y z.1) a := by
  have ho : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := Quot.out_eq _
  unfold place
  rcases Sym2.eq_iff.mp ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    by_cases hxy : x = y
    · rw [hxy]
    · rw [← IsChordValue.pairOn_bind_swap hxy,
        h.pull_swap (fun z : ↥Q => pairOn x y z.1)]

/-- An element cabled along a map is supported on the strands of any set containing those over
which it lies. -/
theorem supportedOn_pull_of_subset {ι₀ : Type*} [DecidableEq ι₀] [Fintype κ]
    (e : κ → Option ι₀) {S : Set κ} (hS : ∀ z, e z ≠ none → z ∈ S)
    (y : CompletedChordAlgebra R ι₀) : SupportedOn R S (pull R e y) :=
  (supportedOn_pull e y).mono hS

/-- The copy of `a` on a chord is supported on the short strands at its ends. -/
theorem supportedOn_place (Q : Finset (ι × ℕ)) (c : Sym2 (ι × ℕ)) :
    SupportedOn R {z : ↥Q | z.1 ∈ c} (place a Q c) := by
  refine supportedOn_pull_of_subset _ (fun z hz => ?_) _
  show z.1 ∈ c
  unfold pairOn at hz
  split_ifs at hz with h1 h2
  · rw [h1]; exact Sym2.out_fst_mem c
  · rw [h2]; exact Sym2.out_snd_mem c
  · exact absurd rfl hz

/-- The copy of `a` on the chord `x y` is supported on the short strands at `x` and `y`. -/
theorem supportedOn_place_mk (h : IsChordValue a) (Q : Finset (ι × ℕ)) (x y : ι × ℕ) :
    SupportedOn R {z : ↥Q | z.1 = x ∨ z.1 = y} (place a Q s(x, y)) := by
  rw [place_mk h]
  refine supportedOn_pull_of_subset _ (fun z hz => ?_) _
  show z.1 = x ∨ z.1 = y
  unfold pairOn at hz
  split_ifs at hz with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl hz

/-- The copies of `a` on two chords without common end point commute. -/
theorem commute_place (Q : Finset (ι × ℕ)) {c d : Sym2 (ι × ℕ)}
    (h : Disjoint c.toFinset d.toFinset) : Commute (place a Q c) (place a Q d) := by
  refine commute_of_supportedOn_of_disjoint ?_ (supportedOn_place Q c) (supportedOn_place Q d)
  rw [Set.disjoint_left]
  exact fun z hc hd => Finset.disjoint_left.mp h (Sym2.mem_toFinset.mpr hc)
    (Sym2.mem_toFinset.mpr hd)

/-- Without chords the product of the copies is the unit. -/
theorem substProd_empty (Q : Finset (ι × ℕ)) : substProd a Q ∅ = 1 := by
  simp [substProd]

/-- One more chord gives one more factor, which may be written on the left. -/
theorem substProd_insert (Q : Finset (ι × ℕ)) {c : Sym2 (ι × ℕ)} {S : Finset (Sym2 (ι × ℕ))}
    (hc : c ∉ S) (hS : Raw.IsValid (insert c S)) :
    substProd a Q (insert c S) = place a Q c * substProd a Q S := by
  unfold substProd
  have hp := (Finset.toList_insert hc).map (place a Q)
  rw [List.map_cons] at hp
  rw [hp.prod_eq' ?_, List.prod_cons]
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList (insert c S))
  intro d e hd he hde
  exact commute_place Q (hS.2 d (Finset.mem_toList.mp hd) e (Finset.mem_toList.mp he) hde)

/-- With one chord the product is the copy on it. -/
theorem substProd_singleton (Q : Finset (ι × ℕ)) {x y : ι × ℕ} (hxy : x ≠ y) :
    substProd a Q {s(x, y)} = place a Q s(x, y) := by
  have hv : Raw.IsValid (insert s(x, y) (∅ : Finset (Sym2 (ι × ℕ)))) := Raw.isValid_singleton hxy
  rw [← Finset.insert_empty, substProd_insert Q (Finset.notMem_empty _) hv, substProd_empty,
    mul_one]

/-- The product of the copies for a union of two sets of chords. -/
theorem substProd_union (Q : Finset (ι × ℕ)) {A B : Finset (Sym2 (ι × ℕ))} (hAB : Disjoint A B)
    (hv : Raw.IsValid (A ∪ B)) :
    substProd a Q (A ∪ B) = substProd a Q A * substProd a Q B := by
  induction A using Finset.induction_on with
  | empty => rw [Finset.empty_union, substProd_empty, one_mul]
  | insert c A hc ih =>
    rw [Finset.insert_union] at hv ⊢
    rw [Finset.disjoint_insert_left] at hAB
    have hc' : c ∉ A ∪ B := by simp [hc, hAB.1]
    rw [substProd_insert Q hc' hv, ih hAB.2 (hv.subset (Finset.subset_insert _ _)),
      substProd_insert Q hc (hv.subset (Finset.insert_subset_insert c Finset.subset_union_left)),
      mul_assoc]

/-- The unit is supported on every set of strands. -/
theorem supportedOn_one (S : Set ι) : SupportedOn R S (1 : CompletedChordAlgebra R ι) := by
  intro d
  rw [GradedCompletion.component_one]
  split_ifs
  · rw [← map_one (ChordAlgebra.of R ι)]
    exact ChordAlgebra.of_mem_supportedOn fun b hb => absurd (Diagram.count_one b) hb
  · exact zero_mem _

/-- The product of the copies is supported on the short strands at the end points. -/
theorem supportedOn_substProd (Q : Finset (ι × ℕ)) {S : Finset (Sym2 (ι × ℕ))}
    (hS : Raw.IsValid S) :
    SupportedOn R {z : ↥Q | z.1 ∈ Raw.points S} (substProd a Q S) := by
  induction S using Finset.induction_on with
  | empty => rw [substProd_empty]; exact supportedOn_one _
  | insert c S hc ih =>
    rw [substProd_insert Q hc hS]
    refine ((supportedOn_place Q c).mono ?_).mul ((ih (hS.subset (Finset.subset_insert _ _))).mono ?_)
    · intro z hz
      exact Raw.mem_points.mpr ⟨c, Finset.mem_insert_self _ _, hz⟩
    · intro z hz
      obtain ⟨d, hd, hzd⟩ := Raw.mem_points.mp hz
      exact Raw.mem_points.mpr ⟨d, Finset.mem_insert_of_mem hd, hzd⟩

/-- Moving the short strands by a one-to-one map moves the copy of `a` on a chord. -/
theorem pull_place (h : IsChordValue a) {Q : Finset (ι × ℕ)} {Q' : Finset (κ × ℕ)}
    {φ : ι × ℕ → κ × ℕ} {e : ↥Q → ↥Q'} {f : ↥Q' → Option ↥Q}
    (hf : ∀ k i, f k = some i ↔ e i = k) (he : ∀ z, (e z).1 = φ z.1) {x y : ι × ℕ}
    (hx : x ∈ Q) (hy : y ∈ Q) :
    pull R f (place a Q s(x, y)) = place a Q' (Sym2.map φ s(x, y)) := by
  have hinj : Function.Injective e := fun i j hij =>
    Option.some_injective _ (((hf (e j) i).mpr hij).symm.trans ((hf (e j) j).mpr rfl))
  have hφ : ∀ u ∈ Q, ∀ v ∈ Q, φ u = φ v → u = v := fun u hu v hv huv =>
    congrArg Subtype.val (@hinj ⟨u, hu⟩ ⟨v, hv⟩ (Subtype.ext (by rw [he, he]; exact huv)))
  rw [Sym2.map_mk, place_mk h, place_mk h, pull_pull]
  refine congrArg (fun g => pull R g a) ?_
  funext w
  rcases hfw : f w with _ | z
  · have hne : ∀ u ∈ Q, w.1 ≠ φ u := fun u hu hwu => by
      have := (hf w ⟨u, hu⟩).mpr (Subtype.ext (by rw [he]; exact hwu.symm))
      simp [hfw] at this
    simp [pairOn, hne x hx, hne y hy]
  · have hew : w.1 = φ z.1 := by rw [← (hf w z).mp hfw, he]
    have e1 : w.1 = φ x ↔ z.1 = x :=
      ⟨fun h' => hφ _ z.2 _ hx (hew.symm.trans h'), fun h' => hew.trans (congrArg φ h')⟩
    have e2 : w.1 = φ y ↔ z.1 = y :=
      ⟨fun h' => hφ _ z.2 _ hy (hew.symm.trans h'), fun h' => hew.trans (congrArg φ h')⟩
    simp [pairOn, e1, e2]

/-- Moving the short strands by a one-to-one map moves the product of the copies. -/
theorem pull_substProd (h : IsChordValue a) {Q : Finset (ι × ℕ)} {Q' : Finset (κ × ℕ)}
    {φ : ι × ℕ → κ × ℕ} {e : ↥Q → ↥Q'} {f : ↥Q' → Option ↥Q}
    (hf : ∀ k i, f k = some i ↔ e i = k) (he : ∀ z, (e z).1 = φ z.1)
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) (hQ : Raw.points S ⊆ Q) :
    pull R f (substProd a Q S) = substProd a Q' (S.image (Sym2.map φ)) := by
  have hinj : Function.Injective e := fun i j hij =>
    Option.some_injective _ (((hf (e j) i).mpr hij).symm.trans ((hf (e j) j).mpr rfl))
  have hφ : Set.InjOn φ (Q : Set (ι × ℕ)) := fun u hu v hv huv =>
    congrArg Subtype.val (@hinj ⟨u, hu⟩ ⟨v, hv⟩ (Subtype.ext (by rw [he, he]; exact huv)))
  induction S using Finset.induction_on with
  | empty => rw [Finset.image_empty, substProd_empty, substProd_empty, map_one]
  | insert c S hc ih =>
    rw [Raw.points_insert] at hQ
    have hsub := Finset.union_subset_iff.mp hQ
    have hS' := hS.subset (Finset.subset_insert c S)
    have hφS : Set.InjOn φ (Raw.points (insert c S) : Set (ι × ℕ)) := hφ.mono fun z hz => by
      rw [Raw.points_insert] at hz
      exact hQ (Finset.mem_coe.mp hz)
    have hc' : Sym2.map φ c ∉ S.image (Sym2.map φ) := fun hm => by
      obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp hm
      exact hc (Raw.map_injOn hφS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hd))
        (Finset.mem_coe.mpr (Finset.mem_insert_self c S)) hdc ▸ hd)
    have hv := hS.image hφS
    rw [Finset.image_insert] at hv ⊢
    rw [substProd_insert Q hc hS, substProd_insert Q' hc' hv, map_mul, ih hS' hsub.2]
    congr 1
    induction c using Sym2.ind with
    | _ x y =>
      exact pull_place h hf he (hsub.1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
        (hsub.1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)))

/-- The value of a moved raw chord set is its product of copies, glued at the moved places. -/
theorem substRaw_image_eq_glue (h : IsChordValue a) {φ : ι × ℕ → κ × ℕ}
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    (hφ : Set.InjOn φ (Raw.points S : Set (ι × ℕ))) :
    substRaw a (S.image (Sym2.map φ)) =
      glue R (fun z : ↥(Raw.points S) => φ z.1) (fun _ => false)
        (substProd a (Raw.points S) S) := by
  let e : ↥(Raw.points S) → ↥(Raw.points (S.image (Sym2.map φ))) := fun z =>
    ⟨φ z.1, by rw [Raw.points_image]; exact Finset.mem_image_of_mem φ z.2⟩
  have hinj : Function.Injective e := fun u v huv =>
    Subtype.ext (hφ u.2 v.2 (congrArg Subtype.val huv))
  have hf : ∀ k i, Function.partialInv e k = some i ↔ e i = k := fun k i =>
    Function.Injective.isPartialInv hinj i k
  unfold substRaw
  rw [← pull_substProd h hf (fun _ => rfl) hS (Finset.Subset.refl _),
    glue_pull_of_injective hf Subtype.val_injective]

/-- Short strands without chords change nothing. -/
theorem glue_substProd (h : IsChordValue a) {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    {Q : Finset (ι × ℕ)} (hQ : Raw.points S ⊆ Q) :
    glue R (fun z : ↥Q => z.1) (fun _ => false) (substProd a Q S) = substRaw a S := by
  let e : ↥(Raw.points S) → ↥Q := fun z => ⟨z.1, hQ z.2⟩
  have hinj : Function.Injective e := fun u v huv =>
    Subtype.ext (congrArg (Subtype.val : ↥Q → _) huv)
  have hf : ∀ k i, Function.partialInv e k = some i ↔ e i = k := fun k i =>
    Function.Injective.isPartialInv hinj i k
  have e1 := pull_substProd h hf (φ := id) (fun _ => rfl) hS (Finset.Subset.refl _)
  rw [Sym2.map_id, Finset.image_id] at e1
  unfold substRaw
  rw [← e1, glue_pull_of_injective hf Subtype.val_injective]

/-- The product of the copies may be formed among more short strands and then glued, those at the
end points keeping their order. -/
theorem substRaw_image (h : IsChordValue a) {φ : ι × ℕ → ι × ℕ}
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    (h1 : ∀ x ∈ Raw.points S, (φ x).1 = x.1)
    (h2 : ∀ x ∈ Raw.points S, ∀ y ∈ Raw.points S, x.1 = y.1 → x.2 < y.2 → (φ x).2 < (φ y).2) :
    substRaw a (S.image (Sym2.map φ)) = substRaw a S := by
  have hinj : Set.InjOn φ (Raw.points S : Set (ι × ℕ)) := fun x hx y hy hxy => by
    have hs : x.1 = y.1 := by rw [← h1 x hx, ← h1 y hy, hxy]
    rcases lt_trichotomy x.2 y.2 with hlt | heq | hlt
    · exact absurd (congrArg Prod.snd hxy) (h2 x hx y hy hs hlt).ne
    · exact Prod.ext hs heq
    · exact absurd (congrArg Prod.snd hxy).symm (h2 y hy x hx hs.symm hlt).ne
  rw [substRaw_image_eq_glue h hS hinj]
  unfold substRaw
  exact glue_congr_of_supportedOn (p := fun z : ↥(Raw.points S) => z.1)
    (q := fun z : ↥(Raw.points S) => φ z.1) (r := fun _ => false) (r' := fun _ => false)
    (S := Set.univ) Subtype.val_injective (fun u v huv => Subtype.ext (hinj u.2 v.2 huv))
    (fun z _ => h1 z.1 z.2) (fun u _ v _ hs hlt => h2 u.1 u.2 v.1 v.2 hs hlt) (fun _ _ => rfl)
    fun _ => ChordAlgebra.mem_supportedOn_univ _

/-- The value does not change under the renumbering of the heights. -/
theorem substRaw_ofRaw (h : IsChordValue a) {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) :
    substRaw a (Diagram.ofRaw S).chords = substRaw a S := by
  rw [Diagram.chords_ofRaw_of_isValid hS, Raw.normalize]
  exact substRaw_image h hS (fun _ _ => rfl)
    fun x hx y _ hs hlt => Raw.rank_lt_rank hx hs hlt

/-- A raw chord set without chords has the value `1`. -/
theorem substRaw_empty : substRaw a (∅ : Finset (Sym2 (ι × ℕ))) = 1 := by
  unfold substRaw
  rw [substProd_empty, glue_one Subtype.val_injective]

/-- If on every strand the end points of `A` lie above those of `B`, the value of the union is the
product of the values. -/
theorem substRaw_union (h : IsChordValue a) {A B : Finset (Sym2 (ι × ℕ))} (hA : Raw.IsValid A)
    (hB : Raw.IsValid B)
    (hlt : ∀ x ∈ Raw.points A, ∀ y ∈ Raw.points B, x.1 = y.1 → y.2 < x.2) :
    substRaw a (A ∪ B) = substRaw a A * substRaw a B := by
  have hdisj : Disjoint (Raw.points A) (Raw.points B) := Finset.disjoint_left.mpr fun z hz hz' =>
    lt_irrefl _ (hlt z hz z hz' rfl)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun c hc hc' => by
    induction c using Sym2.ind with
    | _ x y =>
      exact Finset.disjoint_left.mp hdisj (Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left x y⟩)
        (Raw.mem_points.mpr ⟨_, hc', Sym2.mem_mk_left x y⟩)
  have hv := hA.union hB hdisj
  have hQA : Raw.points A ⊆ Raw.points (A ∪ B) := by
    rw [Raw.points_union]; exact Finset.subset_union_left
  have hQB : Raw.points B ⊆ Raw.points (A ∪ B) := by
    rw [Raw.points_union]; exact Finset.subset_union_right
  conv_lhs => unfold substRaw
  rw [substProd_union _ hAB hv, glue_mul_of_supportedOn Subtype.val_injective ?_
    (supportedOn_substProd _ hA) (supportedOn_substProd _ hB), glue_substProd h hA hQA,
    glue_substProd h hB hQB]
  exact fun u hu v hv' hs => Or.inl (hlt u.1 hu v.1 hv' hs)

end StrandChord
