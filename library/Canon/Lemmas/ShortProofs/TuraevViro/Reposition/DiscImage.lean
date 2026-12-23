/-
A triangulated disc mapped into a complex, with coordinates on the closed disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Collar
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.CellArc
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.DiscRealisation
import Canon.Lemmas.Topology.RadialExtension
import Canon.Lemmas.Triangulation.Realization

/-!
# The cell of an immersed disc

A triangulated disc has coordinates on the closed disc carrying its rim onto the circle; they can
be given on the rim by the coordinates of a second disc with as many sides.  When the disc is
immersed in a space triangulated by the images of its triangles, and the rim does not turn back,
the coordinates present the space as a closed disc with points of the rim identified.

## Main definitions

* `DiscMoves.affineImage π y`: the image of a point under the map of the vertices.
* `DiscMoves.IsCoordinates q w D`: coordinates on the space of a disc.

## Main results

* `DiscMoves.eq_of_affineImage_eq_of_notMem_rimBody`: off the rim nothing is identified.
* `DiscMoves.Disc.exists_coordinates`, `DiscMoves.Disc.exists_coordinates_eq`: coordinates.
* `DiscMoves.exists_isCell`: the characteristic map.
-/

open Set Function Metric Topology Filter AbstractSimplicialComplex BallCut

noncomputable section

namespace ShortProofs.TuraevViroExtended.DiscMoves

section Images

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (π : U → V)

/-- The affine image of a point of a face. -/
def affineImage (y : U → ℝ) : V → ℝ :=
  FunOnFinite.linearMap ℝ ℝ π y

omit [DecidableEq U] in
/-- The affine image sums the weights over each vertex. -/
theorem affineImage_apply (y : U → ℝ) (k : V) :
    affineImage π y k = ∑ i ∈ Finset.univ.filter (fun i => π i = k), y i :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ π y k

omit [DecidableEq U] in
/-- The affine image is continuous. -/
theorem continuous_affineImage : Continuous (affineImage π) :=
  continuous_pi fun k => by
    simp only [affineImage_apply]
    fun_prop

omit [DecidableEq U] in
/-- The image of a face lies in the face of the images. -/
theorem affineImage_mem_closedFace {y : U → ℝ} {s : Finset U} (hy : y ∈ closedFace s) :
    affineImage π y ∈ closedFace (s.image π) := by
  refine ⟨(stdSimplex.map π ⟨y, hy.1⟩).2, fun k hk => ?_⟩
  rw [affineImage_apply]
  exact Finset.sum_eq_zero fun i hi => hy.2 i fun h =>
    hk (Finset.mem_image.2 ⟨i, h, (Finset.mem_filter.1 hi).2⟩)

omit [DecidableEq U] [DecidableEq V] in
/-- Affine images compose. -/
theorem affineImage_comp {W : Type*} [Fintype W] (f : W → U) (y : W → ℝ) :
    affineImage π (affineImage f y) = affineImage (π ∘ f) y :=
  (LinearMap.congr_fun (FunOnFinite.linearMap_comp ℝ ℝ f π) y).symm

/-- The affine image of a vertex. -/
theorem affineImage_single (a : U) (c : ℝ) :
    affineImage π (Pi.single a c) = Pi.single (π a) c := by
  funext k
  rw [affineImage_apply, Finset.sum_filter, Finset.sum_eq_single a]
  · by_cases h : π a = k
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro i _ hi; simp [hi]
  · simp

omit [DecidableEq U] [DecidableEq V] in
/-- The affine image is additive. -/
theorem affineImage_add (y y' : U → ℝ) :
    affineImage π (y + y') = affineImage π y + affineImage π y' :=
  map_add (FunOnFinite.linearMap ℝ ℝ π) y y'

/-- Every point of the face of the images comes from the face. -/
theorem exists_affineImage_eq {x : V → ℝ} {s : Finset U} (hx : x ∈ closedFace (s.image π)) :
    ∃ y ∈ closedFace s, affineImage π y = x := by
  have hsec : ∀ k, ∃ i, k ∈ s.image π → i ∈ s ∧ π i = k := fun k => by
    by_cases hk : k ∈ s.image π
    · obtain ⟨i, hi⟩ := Finset.mem_image.1 hk
      exact ⟨i, fun _ => hi⟩
    · obtain ⟨k', hk'⟩ : (s.image π).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have h1 := hx.1.2
        rw [Finset.sum_eq_zero fun i _ => hx.2 i (by simp [h])] at h1
        exact zero_ne_one h1
      obtain ⟨i, -⟩ := Finset.mem_image.1 hk'
      exact ⟨i, fun h => absurd h hk⟩
  choose g hg using hsec
  refine ⟨stdSimplex.map g ⟨x, hx.1⟩, ⟨(stdSimplex.map g ⟨x, hx.1⟩).2, fun i hi => ?_⟩, ?_⟩
  · show FunOnFinite.linearMap ℝ ℝ g x i = 0
    rw [FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun k hk => by_contra fun h => hi ?_
    exact (Finset.mem_filter.1 hk).2 ▸ (hg k (by_contra fun hk' => h (hx.2 k hk'))).1
  · funext k
    show (stdSimplex.map π (stdSimplex.map g ⟨x, hx.1⟩) : V → ℝ) k = x k
    rw [stdSimplex.map_comp_apply]
    show FunOnFinite.linearMap ℝ ℝ (π ∘ g) x k = x k
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    rw [Finset.sum_eq_single k]
    · by_cases hk : k ∈ s.image π
      · rw [comp_apply, if_pos (hg k hk).2]
      · rw [hx.2 k hk, ite_self]
    · intro i _ hik
      by_cases hi : i ∈ s.image π
      · rw [if_neg (by rw [comp_apply, (hg i hi).2]; exact hik)]
      · rw [hx.2 i hi, ite_self]
    · simp

/-- The affine image is injective on a face whose vertices have different images. -/
theorem eq_of_affineImage_eq {y y' : U → ℝ} {s : Finset U} (hs : Set.InjOn π s)
    (hy : y ∈ closedFace s) (hy' : y' ∈ closedFace s)
    (h : affineImage π y = affineImage π y') : y = y' := by
  funext i
  by_cases hi : i ∈ s
  · have key : ∀ z ∈ (closedFace s : Set (U → ℝ)), affineImage π z (π i) = z i := fun z hz => by
      rw [affineImage_apply, Finset.sum_eq_single i]
      · exact fun j hj hne => hz.2 j fun hjs => hne (hs hjs hi (Finset.mem_filter.1 hj).2)
      · simp
    rw [← key y hy, h, key y' hy']
  · rw [hy.2 i hi, hy'.2 i hi]

variable {π}

omit [Fintype U] [Fintype V] [DecidableEq V] in
/-- A map that separates two vertices is injective on their pair. -/
theorem injOn_pair {a b : U} (h : π a ≠ π b) : Set.InjOn π ({a, b} : Finset U) :=
  fun i hi j hj e => by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    exacts [rfl, absurd e h, absurd e.symm h, rfl]

variable {w : List U} {D : Finset (Finset U)} (hd : Disc w D) (hπ : IsImmersed π w D)
include hd hπ

/-- Off the rim nothing is identified. -/
theorem eq_of_affineImage_eq_of_notMem_rimBody {y y' : U → ℝ} (hy : y ∈ discBody D)
    (hy' : y' ∈ discBody D) (hyr : y ∉ rimBody w)
    (h : affineImage π y = affineImage π y') : y = y' := by
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  obtain ⟨t', ht', hyt'⟩ := mem_iUnion₂.1 hy'
  let supp : (U → ℝ) → Finset U := fun z => Finset.univ.filter fun i => z i ≠ 0
  have hsupp : ∀ {z : U → ℝ} {u : Finset U}, z ∈ closedFace u →
      supp z ⊆ u ∧ z ∈ (closedFace (supp z) : Set (U → ℝ)) := fun {z u} hz =>
    ⟨fun i hi => by_contra fun hiu => (Finset.mem_filter.1 hi).2 (hz.2 i hiu),
      hz.1, fun i hi => by simpa [supp] using hi⟩
  have hst := (hsupp hyt).1
  have hs't' := (hsupp hyt').1
  -- some vertex with weight is inner
  obtain ⟨z, hz, hzw⟩ : ∃ z ∈ supp y, z ∉ w := by
    by_contra hall
    push Not at hall
    obtain ⟨i, hi⟩ : (supp y).Nonempty := by
      by_contra he
      have h1 := hyt.1.2
      rw [Finset.sum_eq_zero fun i _ => by_contra fun h0 =>
        he ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩] at h1
      exact zero_ne_one h1
    by_cases hone : ∀ j ∈ supp y, j = i
    · obtain ⟨⟨j, hj⟩, -⟩ := exists_mem_sides (hall i hi)
      exact hyr (mem_iUnion₂.2 ⟨(i, j), hj, closedFace_subset
        (fun k hk => by simp [hone k hk]) (hsupp hyt).2⟩)
    push Not at hone
    obtain ⟨j, hj, hji⟩ := hone
    have hside := hπ.isSide t ht i (hst hi) j (hst hj) (hall i hi) (hall j hj) (Ne.symm hji)
    obtain ⟨x, hx, hxw⟩ := hπ.exists_inner t ht
    have hsub : supp y ⊆ {i, j} := fun k hk => by
      by_contra hkij
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkij
      have hc := hd.card_eq ht
      have : ({i, j, k} : Finset U) = t := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hst hi, hst hj, hst hk]) (by
          rw [hc, Finset.card_insert_of_notMem (by simp [Ne.symm hji, Ne.symm hkij.1]),
            Finset.card_pair (Ne.symm hkij.2)])
      rw [← this] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hxw (hall _ hi), hxw (hall _ hj), hxw (hall _ hk)]
    rcases hside with hs | hs
    · exact hyr (mem_iUnion₂.2 ⟨(i, j), hs, closedFace_subset hsub (hsupp hyt).2⟩)
    · refine hyr (mem_iUnion₂.2 ⟨(j, i), hs, closedFace_subset ?_ (hsupp hyt).2⟩)
      rwa [Finset.pair_comm]
  -- the images of the supports agree
  have himg : (supp y).image π = (supp y').image π := by
    have key : ∀ {v : U → ℝ} {u : Finset U}, v ∈ closedFace u → ∀ k,
        k ∈ (supp v).image π ↔ affineImage π v k ≠ 0 := fun {v u} hv k => by
      rw [affineImage_apply]
      simp only [supp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Ne, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hv.1.1 i]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
      exact exists_congr fun i => ⟨fun h => ⟨h.2, h.1⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    ext k
    rw [key hyt, key hyt', h]
  have hzt' : z ∈ t' := by
    obtain ⟨z', hz', e⟩ := Finset.mem_image.1 (himg.subset (Finset.mem_image_of_mem π hz))
    exact hπ.injOn_inner t ht z (hst hz) t' ht' z' (hs't' hz') hzw e.symm ▸ hs't' hz'
  -- vertices with one image are one
  have hone : ∀ u ∈ D, z ∈ u → ∀ i ∈ t, ∀ i' ∈ u, π i = π i' → i = i' :=
    fun u hu hzu i hi i' hi' e => by
      by_cases hiw : i ∈ w
      · by_cases hi'w : i' ∈ w
        · exact hπ.corner_inj t ht u hu z (hst hz) hzu hzw i hi i' hi' hiw hi'w e
        · exact (hπ.injOn_inner u hu i' hi' t ht i hi hi'w e.symm).symm
      · exact hπ.injOn_inner t ht i hi u hu i' hi' hiw e
  have hss : supp y' ⊆ supp y := fun i' hi' => by
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (himg.symm.subset (Finset.mem_image_of_mem π hi'))
    exact hone t' ht' hzt' i (hst hi) i' (hs't' hi') e ▸ hi
  exact eq_of_affineImage_eq π (fun i hi i' hi' => hone t ht (hst hz) i (hst hi) i' (hst hi'))
    (hsupp hyt).2 (closedFace_subset hss (hsupp hyt').2) h

omit hπ in
/-- Near a point of the rim nothing on the rim is identified, when the spine does not turn
back. -/
theorem eq_of_affineImage_eq_of_mem_rimBody (hne : ∀ p ∈ sides w, π p.1 ≠ π p.2)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) {y y₁ y₂ : U → ℝ}
    (hy : y ∈ rimBody w) (h₁ : y₁ ∈ rimBody w) (h₂ : y₂ ∈ rimBody w)
    (hn₁ : ∀ i, y i ≠ 0 → y₁ i ≠ 0) (hn₂ : ∀ i, y i ≠ 0 → y₂ i ≠ 0)
    (h : affineImage π y₁ = affineImage π y₂) : y₁ = y₂ := by
  obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hy
  obtain ⟨p, hp, h₁⟩ := mem_iUnion₂.1 h₁
  obtain ⟨q, hq, h₂⟩ := mem_iUnion₂.1 h₂
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hyr.1.2
    rw [Finset.sum_eq_zero fun i _ => hall i] at h1
    exact zero_ne_one h1
  have hbp : b ∈ ({p.1, p.2} : Finset U) := by_contra fun hn => hn₁ b hb (h₁.2 b hn)
  have hbq : b ∈ ({q.1, q.2} : Finset U) := by_contra fun hn => hn₂ b hb (h₂.2 b hn)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbp hbq
  by_cases hpq : p = q
  · subst hpq
    exact eq_of_affineImage_eq π (injOn_pair (hne p hp)) h₁ h₂ h
  -- the sides before and after one corner
  suffices key : ∀ {a c : U} {v₁ v₂ : U → ℝ}, (a, b) ∈ sides w → (b, c) ∈ sides w →
      v₁ ∈ closedFace ({a, b} : Finset U) → v₂ ∈ closedFace ({b, c} : Finset U) →
      affineImage π v₁ = affineImage π v₂ → v₁ = v₂ by
    rcases hbp with e | e <;> rcases hbq with e' | e'
    · exact absurd (sides_inj hd.nodup hp hq (Or.inl (e.symm.trans e'))) hpq
    · subst e
      refine (key (a := q.1) (c := p.2) (by rw [e']; exact hq) hp (by rw [e']; exact h₂) h₁
        h.symm).symm
    · subst e
      exact key (a := p.1) (c := q.2) hp (by rw [e']; exact hq) h₁ (by rw [e']; exact h₂) h
    · exact absurd (sides_inj hd.nodup hp hq (Or.inr (e.symm.trans e'))) hpq
  intro a c v₁ v₂ hab hbc hv₁ hv₂ hv
  have hac : π a ≠ π c := hturn a b c hab hbc
  have hab' : π a ≠ π b := hne _ hab
  have hbc' : π b ≠ π c := hne _ hbc
  have hav : affineImage π v₁ (π a) = v₁ a := by
    rw [affineImage_apply, Finset.sum_eq_single a]
    · intro j hj hja
      refine hv₁.2 j fun hjab => hab' ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, hja, false_or] at hjab
      exact hjab ▸ (Finset.mem_filter.1 hj).2.symm
    · simp
  have ha0 : affineImage π v₂ (π a) = 0 :=
    (affineImage_mem_closedFace π hv₂).2 _ (by simp [hab', hac])
  have hcv : affineImage π v₂ (π c) = v₂ c := by
    rw [affineImage_apply, Finset.sum_eq_single c]
    · intro j hj hjc
      refine hv₂.2 j fun hjbc => hbc' ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, hjc, or_false] at hjbc
      exact hjbc ▸ (Finset.mem_filter.1 hj).2
    · simp
  have hc0 : affineImage π v₁ (π c) = 0 :=
    (affineImage_mem_closedFace π hv₁).2 _ (by simp [Ne.symm hbc', Ne.symm hac])
  have e₁ : v₁ = Pi.single b 1 := eq_single_of_mem_closedFace ⟨hv₁.1, fun i hi => by
    by_cases hia : i = a
    · rw [hia, ← hav, hv, ha0]
    · exact hv₁.2 i (by simpa [hia] using hi)⟩
  have e₂ : v₂ = Pi.single b 1 := eq_single_of_mem_closedFace ⟨hv₂.1, fun i hi => by
    by_cases hic : i = c
    · rw [hic, ← hcv, ← hv, hc0]
    · exact hv₂.2 i (by simpa [hic] using hi)⟩
  rw [e₁, e₂]

end Images

section Coordinates

variable {U : Type*} [Fintype U] [DecidableEq U] {w : List U} {D : Finset (Finset U)}
  {q : (U → ℝ) → ℂ}

/-- `q` carries the space of the disc onto the closed disc and the rim onto the circle. -/
structure IsCoordinates (q : (U → ℝ) → ℂ) (w : List U) (D : Finset (Finset U)) : Prop where
  /-- The coordinates are continuous. -/
  continuousOn : ContinuousOn q (discBody D)
  /-- They are a bijection onto the closed disc. -/
  bijOn : BijOn q (discBody D) (closedBall 0 1)
  /-- The rim goes to the circle. -/
  mem_sphere : ∀ y ∈ discBody D, q y ∈ sphere (0 : ℂ) 1 ↔ y ∈ rimBody w

/-- A disc has coordinates. -/
theorem Disc.exists_coordinates (hd : Disc w D) : ∃ q, IsCoordinates q w D := by
  classical
  obtain ⟨e, he⟩ := hd.isBallPair
  let q : (U → ℝ) → ℂ := fun y => if h : y ∈ discBody D then e ⟨y, h⟩ else 0
  have hq : ∀ y (h : y ∈ discBody D), q y = e ⟨y, h⟩ := fun y h => dif_pos h
  refine ⟨q, continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp e.continuous).congr fun y => (hq y y.2).symm),
    ⟨fun y hy => hq y hy ▸ (e _).2, fun y hy y' hy' h => ?_, fun z hz => ?_⟩, fun y hy => ?_⟩
  · rw [hq y hy, hq y' hy'] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · exact ⟨e.symm ⟨z, hz⟩, (e.symm _).2, by rw [hq _ (e.symm _).2]; simp⟩
  · rw [hq y hy, mem_sphere_zero_iff_norm, ← he ⟨y, hy⟩]

/-- A point of the rim is carried by the vertices of the rim. -/
theorem rimBody_subset_closedFace : rimBody w ⊆ closedFace w.toFinset :=
  iUnion₂_subset fun p hp => closedFace_subset (by
    simp [Finset.insert_subset_iff, (mem_of_mem_sides hp).1, (mem_of_mem_sides hp).2])

/-- A map of the vertices carrying one cycle to another carries the rims bijectively. -/
theorem bijOn_affineImage_rimBody {U₂ : Type*} [Fintype U₂] [DecidableEq U₂] {w₂ : List U₂}
    {f : U₂ → U} (hf : w₂.map f = w) (hw : w.Nodup) :
    BijOn (affineImage f) (rimBody w₂) (rimBody w) := by
  subst hf
  refine ⟨fun y hy => ?_, fun y hy y' hy' h => eq_of_affineImage_eq f (fun a ha b hb e =>
    List.inj_on_of_nodup_map hw (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) e)
    (rimBody_subset_closedFace hy) (rimBody_subset_closedFace hy') h, fun x hx => ?_⟩
  · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨(f p.1, f p.2), by rw [sides_map]; exact List.mem_map.2 ⟨p, hp, rfl⟩,
      by simpa [Finset.image_insert] using affineImage_mem_closedFace f hyp⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    rw [sides_map, List.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := exists_affineImage_eq f (s := {r.1, r.2})
      (by simpa [Finset.image_insert] using hxp)
    exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨r, hr, hy⟩)

/-- **Coordinates with given values on the rim**: a second disc whose cycle maps onto the cycle of
the first has coordinates agreeing with those of the first on the rim. -/
theorem Disc.exists_coordinates_eq {U₂ : Type*} [Fintype U₂] [DecidableEq U₂] {w₂ : List U₂}
    {D₂ : Finset (Finset U₂)} (hd : Disc w D) (hd₂ : Disc w₂ D₂) (hq : IsCoordinates q w D)
    {f : U₂ → U} (hf : w₂.map f = w) :
    ∃ q₂, IsCoordinates q₂ w₂ D₂ ∧ ∀ y ∈ rimBody w₂, q₂ y = q (affineImage f y) := by
  classical
  obtain ⟨e, he⟩ := hd₂.isBallPair
  have hbij := bijOn_affineImage_rimBody hf hd.nodup
  let y₂ : sphere (0 : ℂ) 1 → U₂ → ℝ := fun z => e.symm ⟨z, sphere_subset_closedBall z.2⟩
  have hy₂ : ∀ z, y₂ z ∈ rimBody w₂ := fun z => by
    refine (he (e.symm _)).2 ?_
    rw [e.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 z.2
  have hmem : ∀ z, affineImage f (y₂ z) ∈ rimBody w := fun z => hbij.mapsTo (hy₂ z)
  let φ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun z =>
    ⟨q (affineImage f (y₂ z)), (hq.mem_sphere _ (hd.rimBody_subset (hmem z))).2 (hmem z)⟩
  have hφc : Continuous φ := (hq.continuousOn.comp_continuous ((continuous_affineImage f).comp
    (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))))
    fun z => hd.rimBody_subset (hmem z)).subtype_mk _
  have hφb : Bijective φ := by
    refine ⟨fun z z' h => ?_, fun z => ?_⟩
    · have h1 := hbij.injOn (hy₂ z) (hy₂ z') (hq.bijOn.injOn (hd.rimBody_subset (hmem z))
        (hd.rimBody_subset (hmem z')) (congrArg Subtype.val h))
      exact Subtype.ext (congrArg Subtype.val (e.symm.injective (Subtype.ext h1)) :)
    · obtain ⟨x, hx, hxz⟩ := hq.bijOn.surjOn (sphere_subset_closedBall z.2)
      obtain ⟨y, hy, rfl⟩ := hbij.surjOn ((hq.mem_sphere x hx).1 (hxz ▸ z.2))
      refine ⟨⟨e ⟨y, hd₂.rimBody_subset hy⟩, mem_sphere_zero_iff_norm.2 ((he _).1 hy)⟩,
        Subtype.ext ?_⟩
      simp [φ, y₂, hxz]
  let Φ := Homeomorph.radialExtensionClosedBall (hφc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective φ hφb))
  let q₂ : (U₂ → ℝ) → ℂ := fun y => if h : y ∈ discBody D₂ then Φ (e ⟨y, h⟩) else 0
  have hq₂ : ∀ y (h : y ∈ discBody D₂), q₂ y = Φ (e ⟨y, h⟩) := fun y h => dif_pos h
  refine ⟨q₂, ⟨continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp (Φ.continuous.comp e.continuous)).congr
      fun y => (hq₂ y y.2).symm),
    ⟨fun y hy => hq₂ y hy ▸ (Φ _).2, fun y hy y' hy' h => ?_, fun z hz => ?_⟩, fun y hy => ?_⟩,
    fun y hy => ?_⟩
  · rw [hq₂ y hy, hq₂ y' hy'] at h
    exact congrArg Subtype.val (e.injective (Φ.injective (Subtype.ext h)))
  · refine ⟨e.symm (Φ.symm ⟨z, hz⟩), (e.symm _).2, ?_⟩
    rw [hq₂ _ (e.symm _).2]
    simp
  · rw [hq₂ y hy, mem_sphere_zero_iff_norm, Homeomorph.coe_radialExtensionClosedBall,
      Homeomorph.norm_radialExtension, ← he ⟨y, hy⟩]
  · rw [hq₂ y (hd₂.rimBody_subset hy), Homeomorph.coe_radialExtensionClosedBall]
    refine (Homeomorph.radialExtension_of_mem_sphere _
      ⟨_, mem_sphere_zero_iff_norm.2 ((he ⟨y, hd₂.rimBody_subset hy⟩).1 hy)⟩).trans ?_
    show q (affineImage f (y₂ _)) = _
    simp [y₂]

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
  {L : AbstractSimplicialComplex (Fin n)} {π : U → Fin n}

/-- **The characteristic map**: an immersed disc whose triangles cover a triangulated space, the
rim not turning back, presents it as a disc with points of the rim identified. -/
theorem exists_isCell (h : L.stdRealization ≃ₜ X) (hd : Disc w D) (hπ : IsImmersed π w D)
    (hL : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hq : IsCoordinates q w D) :
    ∃ χ : ℂ → X, IsCell χ ∧
      ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩ := by
  classical
  have hpushL : ∀ y ∈ discBody D, affineImage π y ∈ L.stdRealization := fun y hy => by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    refine mem_biUnion ((hL _).2 ⟨?_, t, ht, subset_rfl⟩) (affineImage_mem_closedFace π hyt)
    rw [Finset.image_nonempty, ← Finset.card_pos, hd.card_eq ht]
    norm_num
  have : CompactSpace (discBody D) := isCompact_iff_compactSpace.1 hd.isBallPair.isCompact
  let E : discBody D ≃ₜ closedBall (0 : ℂ) 1 :=
    (hq.continuousOn.domRestrict.subtype_mk fun y => hq.bijOn.mapsTo y.2).homeoOfEquivCompactToT2
      (f := hq.bijOn.equiv q)
  have hE : ∀ y, (E y : ℂ) = q y := fun y => rfl
  let Q : discBody D → X := fun y => h ⟨affineImage π y, hpushL y y.2⟩
  have hQc : Continuous Q :=
    h.continuous.comp (((continuous_affineImage π).comp continuous_subtype_val).subtype_mk _)
  have hQi : ∀ y y', Q y = Q y' → affineImage π (y : U → ℝ) = affineImage π y' := fun y y' e =>
    congrArg Subtype.val (h.injective e)
  let y₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let χ : ℂ → X := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then Q (E.symm ⟨z, hz⟩) else Q (E.symm y₀)
  have hχ : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1), χ z = Q (E.symm ⟨z, hz⟩) := fun z hz =>
    dif_pos hz
  have hrimiff : ∀ z : closedBall (0 : ℂ) 1,
      (E.symm z : U → ℝ) ∈ rimBody w ↔ (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z => by
    rw [← hq.mem_sphere _ (E.symm z).2]
    show (E (E.symm z) : ℂ) ∈ _ ↔ _
    rw [E.apply_symm_apply]
  have hsep : ∀ z ∈ ball (0 : ℂ) 1, ∀ z' ∈ closedBall (0 : ℂ) 1, χ z = χ z' → z = z' := by
    intro z hz z' hz' hzz
    rw [hχ z (ball_subset_closedBall hz), hχ z' hz'] at hzz
    have hy := eq_of_affineImage_eq_of_notMem_rimBody hd hπ (E.symm _).2 (E.symm _).2 (fun hr =>
      (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 ((hrimiff _).1 hr))) (hQi _ _ hzz)
    exact congrArg Subtype.val (E.symm.injective (Subtype.ext hy))
  refine ⟨χ, ⟨continuousOn_iff_continuous_domRestrict.2
      ((hQc.comp E.symm.continuous).congr fun z => (hχ z z.2).symm), eq_univ_of_forall fun x => ?_,
    fun z hz z' hz' => hsep z hz z' (ball_subset_closedBall hz'),
    disjoint_left.2 fun x ⟨z, hz, hzx⟩ ⟨b, hb, hbx⟩ => (mem_ball_zero_iff.1 hz).ne
      (mem_sphere_zero_iff_norm.1 ((hsep z hz b (sphere_subset_closedBall hb)
        (hzx.trans hbx.symm)) ▸ hb)), fun b hb => ?_⟩, fun y hy => ⟨hpushL y hy, ?_⟩⟩
  · obtain ⟨⟨v, hv⟩, rfl⟩ := h.surjective x
    obtain ⟨s, hs, hvs⟩ := mem_iUnion₂.1 hv
    obtain ⟨-, t, ht, hst⟩ := (hL s).1 hs
    obtain ⟨y, hy, rfl⟩ := exists_affineImage_eq π (closedFace_subset hst hvs)
    refine ⟨E ⟨y, mem_biUnion ht hy⟩, (E _).2, ?_⟩
    rw [hχ _ (E _).2, Subtype.coe_eta, E.symm_apply_apply]
  · set B : closedBall (0 : ℂ) 1 := ⟨b, sphere_subset_closedBall hb⟩
    have hev : ∀ᶠ z : closedBall (0 : ℂ) 1 in 𝓝 B,
        ∀ i, (E.symm B : U → ℝ) i ≠ 0 → (E.symm z : U → ℝ) i ≠ 0 :=
      eventually_all.2 fun i => by
        by_cases hi : (E.symm B : U → ℝ) i = 0
        · exact Eventually.of_forall fun z h0 => absurd hi h0
        · exact (((continuous_apply i).comp (continuous_subtype_val.comp
            E.symm.continuous)).continuousAt.eventually_ne hi).mono fun z hz _ => hz
    obtain ⟨V, hV, hVsub⟩ := (mem_nhds_subtype _ _ _).1 hev
    refine ⟨V, hV, fun z ⟨hzV, hzS⟩ z' ⟨hz'V, hz'S⟩ hzz => ?_⟩
    rw [hχ z (sphere_subset_closedBall hzS), hχ z' (sphere_subset_closedBall hz'S)] at hzz
    exact congrArg Subtype.val (E.symm.injective (Subtype.ext (eq_of_affineImage_eq_of_mem_rimBody
      hd hπ.side_ne hturn ((hrimiff B).2 hb)
      ((hrimiff ⟨z, sphere_subset_closedBall hzS⟩).2 hzS)
      ((hrimiff ⟨z', sphere_subset_closedBall hz'S⟩).2 hz'S)
      (hVsub (a := ⟨z, sphere_subset_closedBall hzS⟩) hzV)
      (hVsub (a := ⟨z', sphere_subset_closedBall hz'S⟩) hz'V) (hQi _ _ hzz))))
  · rw [hχ _ (hq.bijOn.mapsTo hy)]
    have : (⟨q y, hq.bijOn.mapsTo hy⟩ : closedBall (0 : ℂ) 1) = E ⟨y, hy⟩ :=
      Subtype.ext (hE ⟨y, hy⟩).symm
    rw [this, E.symm_apply_apply]

/-- A side covered once gives a point of the circle identified with no other. -/
theorem exists_unique_preimage {h : L.stdRealization ≃ₜ X} {χ : ℂ → X} (hd : Disc w D)
    (hπ : IsImmersed π w D) (hq : IsCoordinates q w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    (hone : ∃ p ∈ sides w, ∀ r ∈ sides w,
      ({π r.1, π r.2} : Finset (Fin n)) = {π p.1, π p.2} → r = p) :
    ∃ b ∈ sphere (0 : ℂ) 1, ∀ b' ∈ sphere (0 : ℂ) 1, χ b' = χ b → b' = b := by
  classical
  obtain ⟨r, hr, hr1⟩ := hone
  let y : U → ℝ := (1 / 2 : ℝ) • Pi.single r.1 1 + (1 / 2 : ℝ) • Pi.single r.2 1
  have hne : r.1 ≠ r.2 := fun e' => hπ.side_ne r hr (congrArg π e')
  have hy₁ : y r.1 = 1 / 2 := by simp [y, hne]
  have hy₂ : y r.2 = 1 / 2 := by simp [y, hne.symm]
  have hyf : y ∈ closedFace {r.1, r.2} := by
    refine ⟨(convex_stdSimplex ℝ U) (single_mem_stdSimplex ℝ r.1) (single_mem_stdSimplex ℝ r.2)
      (by norm_num) (by norm_num) (by norm_num), fun i hi => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [y, hi.1, hi.2]
  have hyr : y ∈ rimBody w := mem_iUnion₂.2 ⟨r, hr, hyf⟩
  have hyD := hd.rimBody_subset hyr
  refine ⟨q y, (hq.mem_sphere y hyD).2 hyr, fun b hb hbb => ?_⟩
  obtain ⟨y', hy'D, rfl⟩ := hq.bijOn.surjOn (sphere_subset_closedBall hb)
  obtain ⟨r', hr', hy'⟩ := mem_iUnion₂.1 ((hq.mem_sphere y' hy'D).1 hb)
  obtain ⟨m', e'⟩ := hχ y' hy'D
  obtain ⟨m, e⟩ := hχ y hyD
  rw [e, e'] at hbb
  have hp : affineImage π y' = affineImage π y := congrArg Subtype.val (h.injective hbb)
  have hpos : ∀ i ∈ ({r.1, r.2} : Finset U), affineImage π y (π i) ≠ 0 := fun i hi => by
    rw [affineImage_apply]
    refine (Finset.sum_pos' (fun j _ => hyf.1.1 j) ⟨i, by simp, ?_⟩).ne'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> [rw [hy₁]; rw [hy₂]] <;> norm_num
  have hsub : ({π r.1, π r.2} : Finset _) ⊆ {π r'.1, π r'.2} := fun k hk => by
    by_contra hk'
    have h0 := (affineImage_mem_closedFace π hy').2 k (by simpa using hk')
    rw [hp] at h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    exacts [hpos r.1 (by simp) h0, hpos r.2 (by simp) h0]
  have heq : r' = r := hr1 r' hr' (Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_pair (hπ.side_ne r hr)]; exact Finset.card_le_two)).symm
  subst heq
  exact congrArg q (eq_of_affineImage_eq π (injOn_pair (hπ.side_ne _ hr)) hy' hyf hp)

end Coordinates

end ShortProofs.TuraevViroExtended.DiscMoves
