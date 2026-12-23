/-
Liftings of chord diagrams on strands: how they behave under renumbering, unions and stacking.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Canon.Lemmas.StrandChord.Monoid

/-!
# Liftings of raw chord sets

The sets of chords lying over a raw chord set are described: how they change with the heights
of the raw chord set, and what they are for a union of two raw chord sets and for a single
chord.  Stacking is described in terms of raw chord sets, and the sets of chords lying over the
chords of a stacked diagram are shown to be the stackings of those lying over the two factors.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The diagram of a valid raw chord set is not changed by a map of points that keeps strands
and the order of heights along each strand. -/
theorem ofRaw_image {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) {φ : ι × ℕ → ι × ℕ}
    (h1 : ∀ x ∈ Raw.points T, (φ x).1 = x.1)
    (h2 : ∀ x ∈ Raw.points T, ∀ y ∈ Raw.points T, x.1 = y.1 → x.2 < y.2 → (φ x).2 < (φ y).2) :
    ofRaw (T.image (Sym2.map φ)) = ofRaw T := by
  apply ext_chords
  unfold ofRaw
  rw [dif_pos hT, dif_pos (hT.image (Raw.injOn_of_strictMono h1 h2))]
  exact Raw.normalize_image h1 h2

/-- The chords of the diagram of a valid raw chord set. -/
theorem chords_ofRaw_of_isValid {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    (ofRaw T).chords = Raw.normalize T := by
  unfold ofRaw
  rw [dif_pos hT]

/-- The end points of the diagram of a valid raw chord set are the ranks of its end points. -/
theorem points_ofRaw {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    Raw.points (ofRaw T).chords = (Raw.points T).image (Raw.rank (Raw.points T)) := by
  rw [chords_ofRaw_of_isValid hT, Raw.normalize, Raw.points_image]

omit [DecidableEq ι] in
/-- Points keep their identity when their strand is read as an optional strand. -/
theorem some_id_injective :
    Function.Injective (Prod.map (some : ι → Option ι) (id : ℕ → ℕ)) :=
  (Option.some_injective ι).prodMap Function.injective_id

omit [DecidableEq ι] in
/-- Chords keep their identity when their strands are read as optional strands. -/
theorem map_some_id_injective :
    Function.Injective (Sym2.map (Prod.map (some : ι → Option ι) (id : ℕ → ℕ))) :=
  Sym2.map.injective some_id_injective

section Lifts

variable [Fintype κ] (f : κ → Option ι)

/-- A set of chords lies over the raw chord set `T` exactly when the projection maps it
one-to-one onto `T`. -/
theorem mem_rawLifts {T : Finset (Sym2 (ι × ℕ))} {S : Finset (Sym2 (κ × ℕ))} :
    S ∈ rawLifts f T ↔ S.card = T.card ∧
      S.image (Sym2.map (Prod.map f id)) = T.image (Sym2.map (Prod.map some id)) := by
  unfold rawLifts
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro c hc
  have hmem : Sym2.map (Prod.map f id) c ∈ T.image (Sym2.map (Prod.map some id)) := by
    rw [← h.2]
    exact Finset.mem_image_of_mem _ hc
  obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp hmem
  induction c using Sym2.ind with
  | _ u v =>
    induction d using Sym2.ind with
    | _ x y =>
      have hx : x ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_left x y⟩
      have hy : y ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_right x y⟩
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hdc
      unfold chordsOver
      rw [Finset.mem_image]
      have key : ∀ (x : ι × ℕ) (u : κ × ℕ), Prod.map some id x = Prod.map f id u →
          f u.1 = some x.1 ∧ u.2 = x.2 := by
        intro x u hxu
        rw [Prod.ext_iff] at hxu
        exact ⟨hxu.1.symm, hxu.2.symm⟩
      rcases hdc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨h1a, h1b⟩ := key x u h1
        obtain ⟨h2a, h2b⟩ := key y v h2
        refine ⟨(u.1, v.1, x, y), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨hx, hy⟩, h1a, h2a, hd⟩
        · simp only
          rw [← h1b, ← h2b]
      · obtain ⟨h1a, h1b⟩ := key x v h1
        obtain ⟨h2a, h2b⟩ := key y u h2
        refine ⟨(u.1, v.1, y, x), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨hy, hx⟩, h2a, h1a, by rw [Sym2.eq_swap]; exact hd⟩
        · simp only
          rw [← h1b, ← h2b]

/-- The projection is one-to-one on a set of chords lying over `T`. -/
theorem rawLifts_injOn {T : Finset (Sym2 (ι × ℕ))} {S : Finset (Sym2 (κ × ℕ))}
    (hS : S ∈ rawLifts f T) :
    Set.InjOn (Sym2.map (Prod.map f id)) (S : Set (Sym2 (κ × ℕ))) := by
  obtain ⟨h1, h2⟩ := (mem_rawLifts f).mp hS
  rw [← Finset.card_image_iff, h2, h1]
  exact Finset.card_image_of_injective _ map_some_id_injective

/-- A chord of a set lying over `T` lies over a chord of `T`. -/
theorem exists_of_mem_rawLifts {T : Finset (Sym2 (ι × ℕ))} {S : Finset (Sym2 (κ × ℕ))}
    (hS : S ∈ rawLifts f T) {c : Sym2 (κ × ℕ)} (hc : c ∈ S) :
    ∃ d ∈ T, Sym2.map (Prod.map some id) d = Sym2.map (Prod.map f id) c := by
  obtain ⟨-, h2⟩ := (mem_rawLifts f).mp hS
  have hmem : Sym2.map (Prod.map f id) c ∈ T.image (Sym2.map (Prod.map some id)) := by
    rw [← h2]
    exact Finset.mem_image_of_mem _ hc
  exact Finset.mem_image.mp hmem

/-- A chord of `T` has a chord over it in every set lying over `T`. -/
theorem exists_over_of_mem {T : Finset (Sym2 (ι × ℕ))} {S : Finset (Sym2 (κ × ℕ))}
    (hS : S ∈ rawLifts f T) {d : Sym2 (ι × ℕ)} (hd : d ∈ T) :
    ∃ c ∈ S, Sym2.map (Prod.map f id) c = Sym2.map (Prod.map some id) d := by
  obtain ⟨-, h2⟩ := (mem_rawLifts f).mp hS
  have hmem : Sym2.map (Prod.map some id) d ∈ S.image (Sym2.map (Prod.map f id)) := by
    rw [h2]
    exact Finset.mem_image_of_mem _ hd
  exact Finset.mem_image.mp hmem

/-- An end point of a set lying over `T` lies over an end point of `T`. -/
theorem exists_of_mem_points_rawLifts {T : Finset (Sym2 (ι × ℕ))} {S : Finset (Sym2 (κ × ℕ))}
    (hS : S ∈ rawLifts f T) {z : κ × ℕ} (hz : z ∈ Raw.points S) :
    ∃ j, f z.1 = some j ∧ (j, z.2) ∈ Raw.points T := by
  obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
  obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS hc
  have hmem : Prod.map f id z ∈ Sym2.map (Prod.map some id) d := by
    rw [hdc]
    exact Sym2.mem_map.mpr ⟨z, hzc, rfl⟩
  obtain ⟨x, hx, hxz⟩ := Sym2.mem_map.mp hmem
  rw [Prod.ext_iff] at hxz
  refine ⟨x.1, hxz.1.symm, ?_⟩
  have : (x.1, z.2) = x := Prod.ext rfl hxz.2.symm
  rw [this]
  exact Raw.mem_points.mpr ⟨d, hd, hx⟩

/-- Two chords of a set lying over a valid `T` whose projections share a point are equal. -/
theorem eq_of_mem_rawLifts {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {S : Finset (Sym2 (κ × ℕ))} (hS : S ∈ rawLifts f T) {c c' : Sym2 (κ × ℕ)} (hc : c ∈ S)
    (hc' : c' ∈ S) {z z' : κ × ℕ} (hz : z ∈ c) (hz' : z' ∈ c')
    (hzz' : Prod.map f id z = Prod.map f id z') : c = c' := by
  obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS hc
  obtain ⟨d', hd', hdc'⟩ := exists_of_mem_rawLifts f hS hc'
  have hm : Prod.map f id z ∈ Sym2.map (Prod.map some id) d := by
    rw [hdc]
    exact Sym2.mem_map.mpr ⟨z, hz, rfl⟩
  have hm' : Prod.map f id z ∈ Sym2.map (Prod.map some id) d' := by
    rw [hdc', hzz']
    exact Sym2.mem_map.mpr ⟨z', hz', rfl⟩
  obtain ⟨x, hx, hxz⟩ := Sym2.mem_map.mp hm
  obtain ⟨x', hx', hxz'⟩ := Sym2.mem_map.mp hm'
  have hinj : Function.Injective (Prod.map (some : ι → Option ι) (id : ℕ → ℕ)) :=
    some_id_injective
  have hxx' : x = x' := hinj (hxz.trans hxz'.symm)
  subst hxx'
  have hdd' : d = d' := hT.eq_of_mem hd hd' hx hx'
  subst hdd'
  exact rawLifts_injOn f hS hc hc' (hdc.symm.trans hdc')

/-- A set of chords lying over a valid raw chord set is valid. -/
theorem isValid_of_mem_rawLifts {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {S : Finset (Sym2 (κ × ℕ))} (hS : S ∈ rawLifts f T) : Raw.IsValid S := by
  have hinj : Function.Injective (Prod.map (some : ι → Option ι) (id : ℕ → ℕ)) :=
    some_id_injective
  constructor
  · intro c hc hdiag
    obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS hc
    apply hT.1 d hd
    induction c using Sym2.ind with
    | _ u v =>
      induction d using Sym2.ind with
      | _ x y =>
        rw [Sym2.mk_isDiag_iff] at hdiag
        subst hdiag
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hdc
        rw [Sym2.mk_isDiag_iff]
        rcases hdc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hinj (h1.trans h2.symm)
        · exact hinj (h1.trans h2.symm)
  · intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hne (eq_of_mem_rawLifts f hT hS hc hc' (Sym2.mem_toFinset.mp hz)
      (Sym2.mem_toFinset.mp hz') rfl)

/-- The projection is one-to-one on the end points of a set lying over a valid raw chord set. -/
theorem injOn_points_of_mem_rawLifts {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {S : Finset (Sym2 (κ × ℕ))} (hS : S ∈ rawLifts f T) :
    Set.InjOn (Prod.map f id) (Raw.points S : Set (κ × ℕ)) := by
  have hinj : Function.Injective (Prod.map (some : ι → Option ι) (id : ℕ → ℕ)) :=
    some_id_injective
  intro z hz z' hz' hzz'
  obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp (Finset.mem_coe.mp hz)
  obtain ⟨c', hc', hzc'⟩ := Raw.mem_points.mp (Finset.mem_coe.mp hz')
  have hcc' : c = c' := eq_of_mem_rawLifts f hT hS hc hc' hzc hzc' hzz'
  subst hcc'
  by_contra hne
  obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS hc
  apply hT.1 d hd
  have hcz : c = s(z, z') := ((Sym2.mem_and_mem_iff hne).mp ⟨hzc, hzc'⟩)
  subst hcz
  induction d using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hdc
    rw [Sym2.mk_isDiag_iff]
    rcases hdc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hinj (h1.trans (hzz'.trans h2.symm))
    · exact hinj (h1.trans (hzz'.symm.trans h2.symm))

/-- The change of heights on the strands `κ` that lies over the change of heights `θ` on the
strands `ι`. -/
def liftReheight (θ : ι → ℕ → ℕ) (z : κ × ℕ) : κ × ℕ :=
  (z.1, (f z.1).elim z.2 (fun j => θ j z.2))

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- The lifted change of heights at a point over the strand `j`. -/
theorem liftReheight_of_eq (θ : ι → ℕ → ℕ) {z : κ × ℕ} {j : ι} (hj : f z.1 = some j) :
    liftReheight f θ z = (z.1, θ j z.2) := by
  unfold liftReheight
  rw [hj]
  rfl

/-- A change of heights that is one-to-one on the end points of `T` carries the sets of chords
lying over `T` to sets of chords lying over the changed `T`. -/
theorem image_liftReheight_mem {T : Finset (Sym2 (ι × ℕ))} {S : Finset (Sym2 (κ × ℕ))}
    (hS : S ∈ rawLifts f T) (θ : ι → ℕ → ℕ)
    (hθ : Set.InjOn (Raw.reheight θ) (Raw.points T : Set (ι × ℕ))) :
    S.image (Sym2.map (liftReheight f θ)) ∈ rawLifts f (T.image (Sym2.map (Raw.reheight θ))) := by
  obtain ⟨h1, h2⟩ := (mem_rawLifts f).mp hS
  let θo : Option ι × ℕ → Option ι × ℕ := fun w => (w.1, w.1.elim w.2 (fun j => θ j w.2))
  have himg : (S.image (Sym2.map (liftReheight f θ))).image (Sym2.map (Prod.map f id)) =
      (T.image (Sym2.map (Raw.reheight θ))).image (Sym2.map (Prod.map some id)) := by
    rw [Raw.image_image_map, Raw.image_image_map]
    have e1 : Prod.map f id ∘ liftReheight f θ = θo ∘ Prod.map f id := rfl
    have e2 : Prod.map some id ∘ Raw.reheight θ = θo ∘ Prod.map some id := rfl
    rw [e1, e2, ← Raw.image_image_map, ← Raw.image_image_map, h2]
  have hcard : (T.image (Sym2.map (Raw.reheight θ))).card = T.card :=
    Finset.card_image_of_injOn (Raw.map_injOn hθ)
  rw [mem_rawLifts]
  refine ⟨le_antisymm ?_ ?_, himg⟩
  · rw [hcard, ← h1]
    exact Finset.card_image_le
  · rw [← Finset.card_image_of_injective _ map_some_id_injective, ← himg]
    exact Finset.card_image_le

/-- Summing over the sets of chords lying over a raw chord set whose heights were changed
one-to-one amounts to summing over the sets of chords lying over the given raw chord set. -/
theorem sum_rawLifts_image {M : Type*} [AddCommMonoid M] {T : Finset (Sym2 (ι × ℕ))}
    (θ : ι → ℕ → ℕ) (hθ : Set.InjOn (Raw.reheight θ) (Raw.points T : Set (ι × ℕ)))
    (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S' ∈ rawLifts f (T.image (Sym2.map (Raw.reheight θ))), F S' =
      ∑ S ∈ rawLifts f T, F (S.image (Sym2.map (liftReheight f θ))) := by
  obtain ⟨θ', hθ'⟩ := Raw.exists_leftInverse_reheight hθ
  have hback : (T.image (Sym2.map (Raw.reheight θ))).image (Sym2.map (Raw.reheight θ')) = T := by
    rw [Raw.image_image_map]
    apply Raw.image_map_eq_self
    intro x hx
    exact Prod.ext rfl (hθ' x hx)
  have hinj' : Set.InjOn (Raw.reheight θ')
      (Raw.points (T.image (Sym2.map (Raw.reheight θ))) : Set (ι × ℕ)) := by
    rw [Raw.points_image]
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have h1 : x.1 = y.1 := by
      have := congrArg Prod.fst huv
      exact this
    have h2 : θ' x.1 (θ x.1 x.2) = θ' y.1 (θ y.1 y.2) := by
      have := congrArg Prod.snd huv
      exact this
    rw [hθ' x hx, hθ' y hy] at h2
    rw [show x = y from Prod.ext h1 h2]
  symm
  refine Finset.sum_nbij' (fun S => S.image (Sym2.map (liftReheight f θ)))
    (fun S' => S'.image (Sym2.map (liftReheight f θ'))) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact image_liftReheight_mem f hS θ hθ
  · intro S' hS'
    have := image_liftReheight_mem f hS' θ' hinj'
    rwa [hback] at this
  · intro S hS
    show (S.image (Sym2.map (liftReheight f θ))).image (Sym2.map (liftReheight f θ')) = S
    rw [Raw.image_image_map]
    apply Raw.image_map_eq_self
    intro z hz
    obtain ⟨j, hj, hjz⟩ := exists_of_mem_points_rawLifts f hS hz
    have hj' : f (liftReheight f θ z).1 = some j := hj
    rw [Function.comp_apply, liftReheight_of_eq f θ' hj', liftReheight_of_eq f θ hj]
    exact Prod.ext rfl (hθ' _ hjz)
  · intro S' hS'
    show (S'.image (Sym2.map (liftReheight f θ'))).image (Sym2.map (liftReheight f θ)) = S'
    rw [Raw.image_image_map]
    apply Raw.image_map_eq_self
    intro z hz
    obtain ⟨j, hj, hjz⟩ := exists_of_mem_points_rawLifts f hS' hz
    rw [Raw.points_image] at hjz
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hjz
    have h1 : x.1 = j := congrArg Prod.fst hxz
    have h2 : θ x.1 x.2 = z.2 := congrArg Prod.snd hxz
    have hj' : f (liftReheight f θ' z).1 = some j := hj
    rw [Function.comp_apply, liftReheight_of_eq f θ hj', liftReheight_of_eq f θ' hj]
    refine Prod.ext rfl ?_
    show θ j (θ' j z.2) = z.2
    rw [← h2, ← h1, hθ' x hx]
  · intro S _
    rfl

/-- The diagrams of the sets of chords lying over a valid raw chord set are not changed when
its heights are changed in an order preserving way. -/
theorem sum_rawLifts_image_ofRaw {M : Type*} [AddCommMonoid M] {T : Finset (Sym2 (ι × ℕ))}
    (hT : Raw.IsValid T) (θ : ι → ℕ → ℕ)
    (hθ : ∀ x ∈ Raw.points T, ∀ y ∈ Raw.points T, x.1 = y.1 → x.2 < y.2 →
      θ x.1 x.2 < θ y.1 y.2)
    (F : Diagram κ → M) :
    ∑ S' ∈ rawLifts f (T.image (Sym2.map (Raw.reheight θ))), F (ofRaw S') =
      ∑ S ∈ rawLifts f T, F (ofRaw S) := by
  have hinj : Set.InjOn (Raw.reheight θ) (Raw.points T : Set (ι × ℕ)) :=
    Raw.injOn_of_strictMono (fun _ _ => rfl) hθ
  rw [sum_rawLifts_image f θ hinj (fun S => F (ofRaw S))]
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  refine ofRaw_image (φ := liftReheight f θ) (isValid_of_mem_rawLifts f hT hS)
    (fun _ _ => rfl) ?_
  intro z hz z' hz' hzz' hlt
  obtain ⟨j, hj, hjz⟩ := exists_of_mem_points_rawLifts f hS hz
  obtain ⟨j', hj', hjz'⟩ := exists_of_mem_points_rawLifts f hS hz'
  have hjj' : j = j' := by
    rw [hzz', hj'] at hj
    exact (Option.some_injective ι hj).symm
  subst hjj'
  rw [liftReheight_of_eq f θ hj, liftReheight_of_eq f θ hj']
  exact hθ _ hjz _ hjz' rfl hlt

/-- The diagrams of the sets of chords lying over the chords of the diagram of a valid raw chord
set are the diagrams of the sets of chords lying over that raw chord set. -/
theorem sum_rawLifts_chords_ofRaw {M : Type*} [AddCommMonoid M] {T : Finset (Sym2 (ι × ℕ))}
    (hT : Raw.IsValid T) (F : Diagram κ → M) :
    ∑ S' ∈ rawLifts f (ofRaw T).chords, F (ofRaw S') = ∑ S ∈ rawLifts f T, F (ofRaw S) := by
  rw [chords_ofRaw_of_isValid hT, Raw.normalize, Raw.rank_eq_reheight]
  apply sum_rawLifts_image_ofRaw f hT
  intro x hx y _ hxy hlt
  exact Raw.rank_lt_rank hx hxy hlt

/-- The only set of chords lying over the empty raw chord set is empty. -/
theorem rawLifts_empty : rawLifts f (∅ : Finset (Sym2 (ι × ℕ))) = {∅} := by
  ext S
  rw [mem_rawLifts, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    exact Finset.card_eq_zero.mp h
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- The part of a set of chords lying over `X ∪ Y` that lies over `X`. -/
theorem filter_mem_rawLifts {X Y : Finset (Sym2 (ι × ℕ))} {S : Finset (Sym2 (κ × ℕ))}
    (hS : S ∈ rawLifts f (X ∪ Y)) :
    S.filter (fun c => Sym2.map (Prod.map f id) c ∈ X.image (Sym2.map (Prod.map some id))) ∈
      rawLifts f X := by
  obtain ⟨-, h2⟩ := (mem_rawLifts f).mp hS
  have himg : (S.filter (fun c => Sym2.map (Prod.map f id) c ∈
      X.image (Sym2.map (Prod.map some id)))).image (Sym2.map (Prod.map f id)) =
      X.image (Sym2.map (Prod.map some id)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hc).2
    · intro hw
      have hw' : w ∈ S.image (Sym2.map (Prod.map f id)) := by
        rw [h2, Finset.image_union]
        exact Finset.mem_union_left _ hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw'
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, hw⟩)
  rw [mem_rawLifts]
  refine ⟨?_, himg⟩
  rw [← Finset.card_image_of_injOn ((rawLifts_injOn f hS).mono
    (Finset.coe_subset.mpr (Finset.filter_subset _ S))), himg,
    Finset.card_image_of_injective _ map_some_id_injective]

/-- Sets of chords lying over disjoint raw chord sets are disjoint. -/
theorem disjoint_of_mem_rawLifts {X Y : Finset (Sym2 (ι × ℕ))} (hXY : Disjoint X Y)
    {S₁ : Finset (Sym2 (κ × ℕ))} (h₁ : S₁ ∈ rawLifts f X) {c : Sym2 (κ × ℕ)} (hc : c ∈ S₁)
    (hc' : Sym2.map (Prod.map f id) c ∈ Y.image (Sym2.map (Prod.map some id))) : False := by
  obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f h₁ hc
  obtain ⟨d', hd', hdc'⟩ := Finset.mem_image.mp hc'
  have : d = d' := map_some_id_injective (hdc.trans hdc'.symm)
  subst this
  exact Finset.disjoint_left.mp hXY hd hd'

/-- The union of sets of chords lying over disjoint raw chord sets lies over their union. -/
theorem union_mem_rawLifts {X Y : Finset (Sym2 (ι × ℕ))} (hXY : Disjoint X Y)
    {S₁ S₂ : Finset (Sym2 (κ × ℕ))} (h₁ : S₁ ∈ rawLifts f X) (h₂ : S₂ ∈ rawLifts f Y) :
    S₁ ∪ S₂ ∈ rawLifts f (X ∪ Y) := by
  obtain ⟨h1a, h1b⟩ := (mem_rawLifts f).mp h₁
  obtain ⟨h2a, h2b⟩ := (mem_rawLifts f).mp h₂
  rw [mem_rawLifts]
  refine ⟨?_, by rw [Finset.image_union, Finset.image_union, h1b, h2b]⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    refine disjoint_of_mem_rawLifts f hXY h₁ hc ?_
    rw [← h2b]
    exact Finset.mem_image_of_mem _ hc'
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hXY, h1a, h2a]

/-- The part over `X` of the union of sets of chords lying over disjoint `X` and `Y`. -/
theorem filter_union_rawLifts {X Y : Finset (Sym2 (ι × ℕ))} (hXY : Disjoint X Y)
    {S₁ S₂ : Finset (Sym2 (κ × ℕ))} (h₁ : S₁ ∈ rawLifts f X) (h₂ : S₂ ∈ rawLifts f Y) :
    (S₁ ∪ S₂).filter (fun c => Sym2.map (Prod.map f id) c ∈
      X.image (Sym2.map (Prod.map some id))) = S₁ := by
  obtain ⟨-, h1b⟩ := (mem_rawLifts f).mp h₁
  ext c
  rw [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hc | hc, hcX⟩
    · exact hc
    · exact (disjoint_of_mem_rawLifts f hXY.symm h₂ hc hcX).elim
  · intro hc
    refine ⟨Or.inl hc, ?_⟩
    rw [← h1b]
    exact Finset.mem_image_of_mem _ hc

/-- Summing over the sets of chords lying over a union of two disjoint raw chord sets amounts to
summing over the pairs of sets of chords lying over the two. -/
theorem sum_rawLifts_union {M : Type*} [AddCommMonoid M] {X Y : Finset (Sym2 (ι × ℕ))}
    (hXY : Disjoint X Y) (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts f (X ∪ Y), F S =
      ∑ S₁ ∈ rawLifts f X, ∑ S₂ ∈ rawLifts f Y, F (S₁ ∪ S₂) := by
  rw [← Finset.sum_product' (f := fun S₁ S₂ => F (S₁ ∪ S₂))]
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2)
    (fun S => (S.filter (fun c => Sym2.map (Prod.map f id) c ∈
        X.image (Sym2.map (Prod.map some id))),
      S.filter (fun c => Sym2.map (Prod.map f id) c ∈
        Y.image (Sym2.map (Prod.map some id))))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    exact union_mem_rawLifts f hXY h₁ h₂
  · intro S hS
    refine Finset.mem_product.mpr ⟨filter_mem_rawLifts f hS, ?_⟩
    rw [Finset.union_comm] at hS
    exact filter_mem_rawLifts f hS
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    refine Prod.ext (filter_union_rawLifts f hXY h₁ h₂) ?_
    show (p.1 ∪ p.2).filter _ = p.2
    rw [Finset.union_comm]
    exact filter_union_rawLifts f hXY.symm h₂ h₁
  · intro S hS
    obtain ⟨-, h2⟩ := (mem_rawLifts f).mp hS
    ext c
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hc
      have : Sym2.map (Prod.map f id) c ∈ (X ∪ Y).image (Sym2.map (Prod.map some id)) := by
        rw [← h2]
        exact Finset.mem_image_of_mem _ hc
      rw [Finset.image_union, Finset.mem_union] at this
      rcases this with h | h
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr ⟨hc, h⟩
  · intro p _
    rfl

/-- The sets of chords lying over a single chord are the single chords over it: one for each
choice of strands over the strands of its two end points. -/
theorem sum_rawLifts_singleton {M : Type*} [AddCommMonoid M] {u v : ι × ℕ} (huv : u ≠ v)
    (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts f {s(u, v)}, F S =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some u.1),
        ∑ b ∈ Finset.univ.filter (fun b => f b = some v.1), F {s((a, u.2), (b, v.2))} := by
  rw [← Finset.sum_product' (f := fun a b => F {s((a, u.2), (b, v.2))})]
  symm
  refine Finset.sum_nbij (fun p => {s((p.1, u.2), (p.2, v.2))}) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_filter] at ha hb
    rw [mem_rawLifts]
    refine ⟨rfl, ?_⟩
    rw [Finset.image_singleton, Finset.image_singleton, Sym2.map_mk, Sym2.map_mk]
    show {s((f p.1, u.2), (f p.2, v.2))} = _
    rw [ha.2, hb.2]
    rfl
  · intro p hp q hq hpq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    rw [Finset.mem_filter] at ha hb ha' hb'
    have h := Finset.singleton_injective hpq
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h2).1
    · exfalso
      apply huv
      have e1 : p.1 = q.2 := (Prod.mk.inj h1).1
      have e2 : u.2 = v.2 := (Prod.mk.inj h1).2
      have e3 : some u.1 = some v.1 := by rw [← ha.2, ← hb'.2, e1]
      exact Prod.ext (Option.some_injective ι e3) e2
  · intro S hS
    have hS' := Finset.mem_coe.mp hS
    obtain ⟨h1, h2⟩ := (mem_rawLifts f).mp hS'
    rw [Finset.card_singleton, Finset.card_eq_one] at h1
    obtain ⟨c, rfl⟩ := h1
    rw [Finset.image_singleton, Finset.image_singleton, Finset.singleton_inj] at h2
    have key : ∀ (x : ι × ℕ) (w : κ × ℕ), Prod.map f id w = Prod.map some id x →
        f w.1 = some x.1 ∧ w = (w.1, x.2) := by
      intro x w hxw
      rw [Prod.ext_iff] at hxw
      exact ⟨hxw.1, Prod.ext rfl hxw.2⟩
    induction c using Sym2.ind with
    | _ z w =>
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h2
      rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · obtain ⟨k1, k2⟩ := key u z e1
        obtain ⟨k3, k4⟩ := key v w e2
        refine ⟨(z.1, w.1), ?_, ?_⟩
        · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨k1, k3⟩
        · show {s((z.1, u.2), (w.1, v.2))} = {s(z, w)}
          rw [← k2, ← k4]
      · obtain ⟨k1, k2⟩ := key v z e1
        obtain ⟨k3, k4⟩ := key u w e2
        refine ⟨(w.1, z.1), ?_, ?_⟩
        · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨k3, k1⟩
        · show {s((w.1, u.2), (z.1, v.2))} = {s(z, w)}
          rw [← k2, ← k4, Sym2.eq_swap]
  · intro p _
    rfl

end Lifts

end Diagram

end StrandChord

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The rank of an end point of a valid raw chord set is below the number of end points of its
diagram on the same strand. -/
theorem rank_lt_count_ofRaw {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) {z : ι × ℕ}
    (hz : z ∈ Raw.points T) : (Raw.rank (Raw.points T) z).2 < (ofRaw T).count z.1 := by
  rw [← mem_points_iff, points_ofRaw hT]
  exact Finset.mem_image.mpr ⟨z, hz, rfl⟩

/-- Stacking in terms of raw chord sets: if all end points of `B` on a strand `a` lie below the
height `c a`, then `B` together with `A` raised by `c` is a raw chord set of the diagram of `A`
stacked on the diagram of `B`. -/
theorem ofRaw_union_image_add {A B : Finset (Sym2 (ι × ℕ))} (hA : Raw.IsValid A)
    (hB : Raw.IsValid B) (c : ι → ℕ) (hc : ∀ z ∈ Raw.points B, z.2 < c z.1) :
    ofRaw (B ∪ A.image (Sym2.map (fun z => (z.1, z.2 + c z.1)))) = ofRaw A * ofRaw B := by
  set σ : ι × ℕ → ι × ℕ := fun z => (z.1, z.2 + c z.1) with hσ
  set φ : ι × ℕ → ι × ℕ := fun z =>
    if z.2 < c z.1 then Raw.rank (Raw.points B) z
    else (z.1, (Raw.rank (Raw.points A) (z.1, z.2 - c z.1)).2 + (ofRaw B).count z.1) with hφ
  have hσinj : Function.Injective σ := by
    intro x y hxy
    have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
    have h2 : x.2 + c x.1 = y.2 + c y.1 := (Prod.mk.inj hxy).2
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  have hφB : ∀ z ∈ Raw.points B, φ z = Raw.rank (Raw.points B) z := by
    intro z hz
    simp only [hφ]
    rw [if_pos (hc z hz)]
  have hφA : ∀ y ∈ Raw.points A,
      φ (σ y) = (y.1, (Raw.rank (Raw.points A) y).2 + (ofRaw B).count y.1) := by
    intro y _
    simp only [hφ, hσ]
    rw [if_neg (by omega), Nat.add_sub_cancel]
  have hvalid : Raw.IsValid (B ∪ A.image (Sym2.map σ)) := by
    refine hB.union (hA.image (hσinj.injOn)) ?_
    rw [Raw.points_image, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz'
    have := hc _ hz
    simp only [hσ] at this
    omega
  have himage : (B ∪ A.image (Sym2.map σ)).image (Sym2.map φ) = (ofRaw A * ofRaw B).chords := by
    rw [chords_mul, chords_ofRaw_of_isValid hA, chords_ofRaw_of_isValid hB, Finset.image_union,
      Raw.image_image_map, Raw.normalize, Raw.normalize, Raw.image_image_map,
      Raw.image_map_congr hφB]
    congr 1
    apply Raw.image_map_congr
    intro y hy
    rw [Function.comp_apply, hφA y hy]
    rfl
  have h1 : ∀ z ∈ Raw.points (B ∪ A.image (Sym2.map σ)), (φ z).1 = z.1 := by
    intro z _
    simp only [hφ]
    split_ifs <;> rfl
  have h2 : ∀ z ∈ Raw.points (B ∪ A.image (Sym2.map σ)),
      ∀ z' ∈ Raw.points (B ∪ A.image (Sym2.map σ)), z.1 = z'.1 → z.2 < z'.2 →
        (φ z).2 < (φ z').2 := by
    intro z hz z' hz' hzz' hlt
    rw [Raw.points_union, Raw.points_image, Finset.mem_union] at hz hz'
    rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · rw [hφB z hz, hφB z' hz']
      exact Raw.rank_lt_rank hz hzz' hlt
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hz'
      rw [hφB z hz, hφA y' hy']
      have := rank_lt_count_ofRaw hB hz
      have e : z.1 = y'.1 := hzz'
      rw [e] at this
      simp only
      omega
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      have := hc z' hz'
      have e : y.1 = z'.1 := hzz'
      simp only [hσ] at hlt
      rw [e] at hlt
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hz'
      rw [hφA y hy, hφA y' hy']
      have e : y.1 = y'.1 := hzz'
      simp only [hσ] at hlt
      rw [e] at hlt
      have := Raw.rank_lt_rank hy e (by omega : y.2 < y'.2)
      simp only
      rw [e]
      omega
  rw [← ofRaw_image hvalid h1 h2, himage, ofRaw_chords]

section Lifts

variable [Fintype κ] (f : κ → Option ι)

/-- The sets of chords lying over the chords of a stacked diagram give the stackings of the
diagrams of the sets of chords lying over the chords of the two factors. -/
theorem sum_rawLifts_mul {M : Type*} [AddCommMonoid M] (D E : Diagram ι) (F : Diagram κ → M) :
    ∑ S ∈ rawLifts f (D * E).chords, F (ofRaw S) =
      ∑ A ∈ rawLifts f D.chords, ∑ B ∈ rawLifts f E.chords, F (ofRaw A * ofRaw B) := by
  have hdisj : Disjoint E.chords
      (D.chords.image (Sym2.map (Raw.reheight (fun j h => h + E.count j)))) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hc'
    induction d using Sym2.ind with
    | _ x y =>
      have hx : Raw.reheight (fun j h => h + E.count j) x ∈ Raw.points E.chords :=
        Raw.mem_points.mpr ⟨_, hc, by rw [Sym2.map_mk]; exact Sym2.mem_mk_left _ _⟩
      have := (E.mem_points_iff _ _).mp hx
      change x.2 + E.count x.1 < E.count x.1 at this
      omega
  have hinj : Set.InjOn (Raw.reheight (fun j h => h + E.count j))
      (Raw.points D.chords : Set (ι × ℕ)) := by
    intro x _ y _ hxy
    have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
    have h2 : x.2 + E.count x.1 = y.2 + E.count y.1 := (Prod.mk.inj hxy).2
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  have hre : (fun x : ι × ℕ => (x.1, x.2 + E.count x.1)) =
      Raw.reheight (fun j h => h + E.count j) := rfl
  rw [chords_mul, hre, sum_rawLifts_union f hdisj (fun S => F (ofRaw S)), Finset.sum_comm,
    sum_rawLifts_image f (fun j h => h + E.count j) hinj
      (fun S => ∑ B ∈ rawLifts f E.chords, F (ofRaw (B ∪ S)))]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro B hB
  refine congrArg F ?_
  have hA' := isValid_of_mem_rawLifts f D.isValid_chords hA
  have hB' := isValid_of_mem_rawLifts f E.isValid_chords hB
  have himg : A.image (Sym2.map (liftReheight f (fun j h => h + E.count j))) =
      A.image (Sym2.map (fun z => (z.1, z.2 + (f z.1).elim 0 E.count))) := by
    apply Raw.image_map_congr
    intro z hz
    obtain ⟨j, hj, -⟩ := exists_of_mem_points_rawLifts f hA hz
    rw [liftReheight_of_eq f _ hj, hj]
    rfl
  rw [himg]
  refine ofRaw_union_image_add hA' hB' (fun a => (f a).elim 0 E.count) ?_
  intro z hz
  obtain ⟨j, hj, hjz⟩ := exists_of_mem_points_rawLifts f hB hz
  rw [hj]
  exact (E.mem_points_iff j z.2).mp hjz

/-- Over the diagram without chords lies only the diagram without chords. -/
theorem sum_rawLifts_one {M : Type*} [AddCommMonoid M] (F : Diagram κ → M) :
    ∑ S ∈ rawLifts f (1 : Diagram ι).chords, F (ofRaw S) = F 1 := by
  rw [chords_one, rawLifts_empty, Finset.sum_singleton]
  rfl

end Lifts

end Diagram

end StrandChord
