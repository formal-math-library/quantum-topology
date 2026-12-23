/-
The weights at the vertices before and after a bistellar flip.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Linked
import Canon.Lemmas.SpineCalculus.Moves.Star
import Canon.Lemmas.SpineCalculus.Moves.Weights.PointWeights

/-!
# Weights at the vertices and flips

The five names of a flip are five vertices. A point of the patch has, before and after the flip,
the five weights of its names there and no other weight. So the weights at the vertices are
changed only at points that have, before the flip, no weight zero at a name outside `P`. If the
weights separate the points of a region that contains the patch, and every other tetrahedron of
the region lacks a vertex named in `P`, they still do so after the flip.

## Main definitions

* `SpineCalculus.LinkedTriangulation.FlipSite.nameVertex`: the vertex with a given name.

## Main results

* `SpineCalculus.LinkedTriangulation.FlipSite.pointWeight_flip_eq`: where weights are kept.
* `SpineCalculus.LinkedTriangulation.FlipSite.isRegion_flip`: the region stays.
* `SpineCalculus.LinkedTriangulation.FlipSite.injOn_pointWeight_flip`: they still separate.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation.FlipSite

variable {M : Type*} [TopologicalSpace M] {X : LinkedTriangulation M} {P : Finset (Fin 5)}
  (s : X.FlipSite P)

open Classical in
/-- The vertex with a given name: a corner of an old tetrahedron, or, for the missed name of a
single one, its barycentre. -/
def nameVertex (n : Fin 5) : M :=
  if h : ∃ p : ↥P, (p : Fin 5) ≠ n then
    cornerPoint X.quasiRegular (s.tet h.choose) (place h.choose (s.order h.choose) n)
  else point X.tri X.quasiRegular.1 (s.tet ⟨_, s.nonempty.choose_spec⟩) stdSimplex.barycenter

/-- The vertex with a name, in any old tetrahedron that has it. -/
theorem cornerPoint_place {p : ↥P} {n : Fin 5} (h : (p : Fin 5) ≠ n) :
    cornerPoint X.quasiRegular (s.tet p) (place p (s.order p) n) = s.nameVertex n := by
  have hex : ∃ p : ↥P, (p : Fin 5) ≠ n := ⟨p, h⟩
  rw [nameVertex, dif_pos hex]
  obtain rfl | hne := eq_or_ne p hex.choose
  · rfl
  obtain ⟨h1, h2⟩ := s.glue p hex.choose hne
  have hb : place p (s.order p) n ≠ place p (s.order p) hex.choose := fun e =>
    hex.choose_spec (Patch.place_injOn h.symm (Subtype.coe_injective.ne hne.symm) e).symm
  have := cornerPoint_neighbourSide X.quasiRegular (t := s.tet p) hb
  rw [congrArg Prod.fst h1, h2] at this
  rw [← this]
  congr 1
  refine name_injective (hex.choose : Fin 5) (s.order hex.choose) ?_
  rw [name_corr, name_place _ h.symm, name_place _ hex.choose_spec.symm,
    Equiv.swap_apply_of_ne_of_ne h.symm hex.choose_spec.symm]

/-- The corners of an old tetrahedron are the vertices with their names. -/
theorem cornerPoint_tet (p : ↥P) (a : Fin 4) :
    cornerPoint X.quasiRegular (s.tet p) a = s.nameVertex (name p (s.order p) a) := by
  rw [← s.cornerPoint_place (name_ne _ _ _).symm, place_name]

/-- The missed name of a single old tetrahedron is its barycentre. -/
theorem nameVertex_of_forall_eq {n : Fin 5} (h : ∀ p : ↥P, (p : Fin 5) = n) (p : ↥P) :
    s.nameVertex n = point X.tri X.quasiRegular.1 (s.tet p) stdSimplex.barycenter := by
  rw [nameVertex, dif_neg fun ⟨p, hp⟩ => hp (h p)]
  exact congrArg (fun p => point X.tri X.quasiRegular.1 (s.tet p) stdSimplex.barycenter)
    (Subtype.ext ((h _).trans (h p).symm))

/-- At a flip of a single tetrahedron its barycentre is none of its corners. -/
theorem nameVertex_ne_of_forall_eq {n v : Fin 5} (h : ∀ p : ↥P, (p : Fin 5) = n) (hv : v ≠ n) :
    s.nameVertex n ≠ s.nameVertex v := by
  obtain ⟨p, hp⟩ := s.nonempty
  have hpv : ((⟨p, hp⟩ : ↥P) : Fin 5) ≠ v := fun e => hv (e.symm.trans (h _))
  rw [s.nameVertex_of_forall_eq h ⟨p, hp⟩, ← s.cornerPoint_place hpv]
  intro he
  obtain ⟨b, hb⟩ := exists_ne (place p (s.order ⟨p, hp⟩) v)
  have := congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) b)
    (tetMap_injective X.quasiRegular _ he :
      (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) = ⟨Pi.single _ 1, _⟩)
  exact (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (this.trans (Pi.single_eq_of_ne hb _))

/-- The five vertices are different. -/
theorem nameVertex_injective : Function.Injective s.nameVertex := by
  intro v w h
  by_contra hvw
  by_cases h1 : ∃ n, ∀ p : ↥P, (p : Fin 5) = n
  · obtain ⟨n, hn⟩ := h1
    obtain rfl | hv := eq_or_ne v n
    · exact s.nameVertex_ne_of_forall_eq hn (Ne.symm hvw) h
    obtain rfl | hw := eq_or_ne w n
    · exact s.nameVertex_ne_of_forall_eq hn hv h.symm
    · obtain ⟨p, hp⟩ := s.nonempty
      have e : ∀ u, u ≠ n → ((⟨p, hp⟩ : ↥P) : Fin 5) ≠ u := fun u hu he =>
        hu (he.symm.trans (hn _))
      rw [← s.cornerPoint_place (e v hv), ← s.cornerPoint_place (e w hw)] at h
      exact hvw (Patch.place_injOn (e v hv).symm (e w hw).symm (cornerPoint_injective _ _ h))
  push Not at h1
  have key : ∀ n, ∃ p : ↥P, (p : Fin 5) ≠ n := h1
  by_cases hex : ∃ p : ↥P, (p : Fin 5) ≠ v ∧ (p : Fin 5) ≠ w
  · obtain ⟨p, hv, hw⟩ := hex
    rw [← s.cornerPoint_place hv, ← s.cornerPoint_place hw] at h
    exact hvw (Patch.place_injOn hv.symm hw.symm (cornerPoint_injective _ _ h))
  push Not at hex
  obtain ⟨p, hpv⟩ := key v
  obtain ⟨p', hpw⟩ := key w
  have hp : (p : Fin 5) = w := hex p hpv
  have hp' : (p' : Fin 5) = v := by_contra fun hne => hpw (hex p' hne)
  have hP : P = {v, w} := Finset.Subset.antisymm (fun u hu => by
    rcases eq_or_ne u v with rfl | huv
    · simp
    · exact mem_insert_of_mem (mem_singleton.2 (hex ⟨u, hu⟩ huv)))
    (by simp [insert_subset_iff, ← hp, ← hp'])
  refine s.apex_ne (by rw [hP, card_pair hvw]) p p'
    (fun e => hvw (by rw [← hp, ← hp', e])) ?_
  show cornerPoint X.quasiRegular _ _ = cornerPoint X.quasiRegular _ _
  rw [s.cornerPoint_place (fun e => ?_), s.cornerPoint_place (fun e => ?_), hp, hp', h]
  · exact hvw (hp'.symm.trans (e.trans hp))
  · exact hvw ((hp.symm.trans (e.trans hp')).symm)

/-- The weights of a point of an old tetrahedron are those at its names. -/
theorem pointWeight_tet (p : ↥P) (x : stdSimplex ℝ (Fin 4)) :
    pointWeight X.quasiRegular (tetMap X.quasiRegular (s.tet p) x) =
      Function.extend s.nameVertex (weight p (s.order p) x) 0 := by
  funext c
  by_cases hc : ∃ n, s.nameVertex n = c
  · obtain ⟨n, rfl⟩ := hc
    rw [s.nameVertex_injective.extend_apply]
    obtain rfl | hn := eq_or_ne n (p : Fin 5)
    · rw [weight_self, pointWeight_tetMap_of_ne]
      intro a h
      rw [s.cornerPoint_tet p a] at h
      exact name_ne _ _ _ (s.nameVertex_injective h)
    · rw [← s.cornerPoint_place hn.symm, pointWeight_tetMap_cornerPoint]
      conv_rhs => rw [← name_place (s.order p) hn, weight_name]
  · rw [Function.extend_apply' _ _ _ hc, pointWeight_tetMap_of_ne]
    · rfl
    · exact fun a h => hc ⟨_, (s.cornerPoint_tet p a).symm.trans h⟩

variable [T2Space M] (ord : ↥Pᶜ → Perm (Fin 4))

/-- The corners of a new tetrahedron are the vertices with their names. -/
theorem cornerPoint_flip_inr (q : ↥Pᶜ) (a : Fin 4) :
    cornerPoint (s.flip ord).quasiRegular (.inr q) a = s.nameVertex (name q (ord q) a) := by
  by_cases h : ∃ p : ↥P, (p : Fin 5) ≠ name q (ord q) a
  · obtain ⟨p, hne⟩ := h
    exact (s.cornerPoint_inr ord q a p hne).trans (s.cornerPoint_place hne)
  push Not at h
  obtain ⟨p, hp⟩ := s.nonempty
  have hn : name q (ord q) a = p := (h ⟨p, hp⟩).symm
  have hP : P = {p} := eq_singleton_iff_unique_mem.2 ⟨hp, fun v hv => (h ⟨v, hv⟩).trans hn⟩
  rw [s.nameVertex_of_forall_eq h ⟨p, hp⟩]
  exact s.toPatch.corner_flipped_centre ord X.quasiRegular.1 s.nonempty s.nonempty_compl q a ⟨p, hp⟩
    hP hn

/-- The weights after the flip of a point of a new tetrahedron are those at its names. -/
theorem pointWeight_inr (q : ↥Pᶜ) (x : stdSimplex ℝ (Fin 4)) :
    pointWeight (s.flip ord).quasiRegular (tetMap (s.flip ord).quasiRegular (.inr q) x) =
      Function.extend s.nameVertex (weight q (ord q) x) 0 := by
  funext c
  by_cases hc : ∃ n, s.nameVertex n = c
  · obtain ⟨n, rfl⟩ := hc
    rw [s.nameVertex_injective.extend_apply]
    obtain rfl | hn := eq_or_ne n (q : Fin 5)
    · rw [weight_self, pointWeight_tetMap_of_ne]
      intro a h
      rw [s.cornerPoint_flip_inr ord q a] at h
      exact name_ne _ _ _ (s.nameVertex_injective h)
    · have h := s.cornerPoint_flip_inr ord q (place q (ord q) n)
      rw [name_place _ hn] at h
      rw [← h, pointWeight_tetMap_cornerPoint]
      conv_rhs => rw [← name_place (ord q) hn, weight_name]
  · rw [Function.extend_apply' _ _ _ hc, pointWeight_tetMap_of_ne]
    · rfl
    · exact fun a h => hc ⟨_, (s.cornerPoint_flip_inr ord q a).symm.trans h⟩

/-- A point of a kept tetrahedron keeps its weights. -/
theorem pointWeight_inl (t : {t : X.tri.Tet // t ∉ Set.range s.tet}) (x : stdSimplex ℝ (Fin 4)) :
    pointWeight (s.flip ord).quasiRegular (tetMap (s.flip ord).quasiRegular (.inl t) x) =
      pointWeight X.quasiRegular (tetMap X.quasiRegular t.1 x) := by
  funext c
  rw [pointWeight_tetMap, pointWeight_tetMap]
  rfl

/-- A point of an outer side keeps its weights. -/
theorem pointWeight_outer (p : ↥P) (q : ↥Pᶜ) (z : stdSimplex ℝ (Fin 4))
    (hz : (z : Fin 4 → ℝ) (place p (s.order p) q) = 0) :
    pointWeight (s.flip ord).quasiRegular (tetMap X.quasiRegular (s.tet p) z) =
      pointWeight X.quasiRegular (tetMap X.quasiRegular (s.tet p) z) := by
  have hm : tetMap (s.flip ord).quasiRegular (.inr q)
      (renamePoint (corr p q (s.order p) (ord q)) z) = tetMap X.quasiRegular (s.tet p) z :=
    Patch.flipMap_corresp X.quasiRegular.1 s.nonempty (.flip (X := s.toPatch) (ord := ord) p q) z hz
  conv_lhs => rw [← hm]
  rw [s.pointWeight_inr ord, s.pointWeight_tet,
    weight_corr (Patch.coe_ne p q) _ _ z _ hz (renamePoint_apply_apply _ z)]

/-- The weights are kept at a point with weight zero at a name outside `P`. -/
theorem pointWeight_flip_eq {m : M} {q : ↥Pᶜ}
    (h : pointWeight X.quasiRegular m (s.nameVertex q) = 0) :
    pointWeight (s.flip ord).quasiRegular m = pointWeight X.quasiRegular m := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq X.quasiRegular m
  by_cases ht : t ∈ Set.range s.tet
  · obtain ⟨p, rfl⟩ := ht
    refine s.pointWeight_outer ord p q x ?_
    rwa [← s.cornerPoint_place (p := p) (Patch.coe_ne p q), pointWeight_tetMap_cornerPoint] at h
  · exact s.pointWeight_inl ord ⟨t, ht⟩ x

/-- The weights were the same at a point that has weight zero at a name in `P` after the flip. -/
theorem pointWeight_flip_eq' {m : M} {p : ↥P}
    (h : pointWeight (s.flip ord).quasiRegular m (s.nameVertex p) = 0) :
    pointWeight (s.flip ord).quasiRegular m = pointWeight X.quasiRegular m := by
  obtain ⟨u, x, rfl⟩ := exists_tetMap_eq (s.flip ord).quasiRegular m
  rcases u with t | q
  · exact s.pointWeight_inl ord t x
  · rw [s.pointWeight_inr ord, s.nameVertex_injective.extend_apply] at h
    obtain ⟨z, rfl⟩ : ∃ z, renamePoint (corr p q (s.order p) (ord q)) z = x :=
      ⟨renamePoint (corr p q (s.order p) (ord q))⁻¹ x, by
        rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]⟩
    have hz : (z : Fin 4 → ℝ) (place p (s.order p) q) = 0 := by
      have e := weight_name q (ord q) (renamePoint (corr p q (s.order p) (ord q)) z)
        (place q (ord q) p)
      rw [name_place _ (Patch.coe_ne p q), h] at e
      rw [← renamePoint_apply_apply (corr p q (s.order p) (ord q)) z,
        corr_place _ _ (Patch.coe_ne p q)]
      exact e.symm
    have hm : tetMap (s.flip ord).quasiRegular (.inr q)
        (renamePoint (corr p q (s.order p) (ord q)) z) = tetMap X.quasiRegular (s.tet p) z :=
      Patch.flipMap_corresp X.quasiRegular.1 s.nonempty (.flip (X := s.toPatch) (ord := ord) p q) z
        hz
    rw [hm]
    exact s.pointWeight_outer ord p q z hz

/-- The weights are kept on the link. -/
theorem pointWeight_flip_of_mem_carrier {m : M} (hm : m ∈ X.carrier) :
    pointWeight (s.flip ord).quasiRegular m = pointWeight X.quasiRegular m := by
  obtain ⟨e, he, hme⟩ := Set.mem_iUnion₂.1 hm
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  rw [edgeSet_edgeOf X.quasiRegular.1 hab] at hme
  obtain ⟨x, hx, rfl⟩ := hme
  by_cases ht : t ∈ Set.range s.tet
  · obtain ⟨p, rfl⟩ := ht
    have hsub : ¬ Pᶜ ⊆ {name p (s.order p) a, name p (s.order p) b} := fun hsub =>
      s.notMem _ he ⟨p, _, _, name_ne _ _ _, name_ne _ _ _, (name_injective _ _).ne hab, hsub,
        by rw [place_name, place_name]⟩
    obtain ⟨q, hq, hq'⟩ := Finset.not_subset.1 hsub
    have hqp : (p : Fin 5) ≠ q := Patch.coe_ne p ⟨q, hq⟩
    refine s.pointWeight_outer ord p ⟨q, hq⟩ x (hx _ ?_ ?_) <;> intro e <;>
      apply hq' <;> simp [← e, name_place _ hqp.symm]
  · exact s.pointWeight_inl ord ⟨t, ht⟩ x

/-- A point of a new tetrahedron lies in an old one. -/
theorem exists_tetMap_tet_eq (q : ↥Pᶜ) (x : stdSimplex ℝ (Fin 4)) :
    ∃ p z, tetMap X.quasiRegular (s.tet p) z = tetMap (s.flip ord).quasiRegular (.inr q) x := by
  let u : FlipPoint P := Patch.backWeights ord s.nonempty q x
  obtain ⟨p, hp, hp0⟩ := u.2.2
  exact ⟨⟨p, hp⟩, _, (landing_eq (s.agree_point X.quasiRegular.1) u ⟨p, hp⟩ hp0).symm⟩

/-- A point of an old tetrahedron lies in a new one. -/
theorem exists_tetMap_inr_eq (p : ↥P) (z : stdSimplex ℝ (Fin 4)) :
    ∃ q x, tetMap (s.flip ord).quasiRegular (.inr q) x = tetMap X.quasiRegular (s.tet p) z := by
  obtain ⟨q, hq, hq0⟩ := (s.toPatch.fwdWeights s.nonempty_compl p z).2.2
  refine ⟨⟨q, hq⟩, piece q (ord ⟨q, hq⟩) _ hq0,
    landing_weight (s.agree_point X.quasiRegular.1) _ p z ?_⟩
  show shift (P := Pᶜ) _ (weight q _ (piece q _ _ hq0)) = _
  rw [weight_piece]
  exact shift_shift s.nonempty_compl _ (isFlipPoint_weight p.2 _ z)

variable {R : Set M} (hR : IsRegion X.quasiRegular R)
  (hs : ∀ p, s.tet p ∈ cellsIn X.quasiRegular R)

include hR hs in
/-- The tetrahedra in the region after the flip are the kept ones there and all new ones. -/
theorem inr_mem_cellsIn_flip (q : ↥Pᶜ) :
    (Sum.inr q : s.toPatch.NewTet) ∈ cellsIn (s.flip ord).quasiRegular R := by
  obtain ⟨p, z, hz⟩ := s.exists_tetMap_tet_eq ord q stdSimplex.barycenter
  show _ ∈ R
  rw [← hz]
  exact hR.tetMap_mem (hs p) z

include hR hs in
/-- The region of a flip is a region after it. -/
theorem isRegion_flip : IsRegion (s.flip ord).quasiRegular R := by
  refine Set.Subset.antisymm ?_ fun m hm => ?_
  · rintro m hm
    obtain ⟨u, hu, x, rfl⟩ := Set.mem_iUnion₂.1 hm
    rcases u with t | q
    · exact hR.tetMap_mem (t := t.1) hu x
    · obtain ⟨p, z, hz⟩ := s.exists_tetMap_tet_eq ord q x
      exact hz ▸ hR.tetMap_mem (hs p) z
  · obtain ⟨t, ht, x, rfl⟩ := hR.exists_tetMap_eq hm
    by_cases htr : t ∈ Set.range s.tet
    · obtain ⟨p, rfl⟩ := htr
      obtain ⟨q, y, hy⟩ := s.exists_tetMap_inr_eq ord p x
      exact Set.mem_biUnion (s.inr_mem_cellsIn_flip ord hR hs q) ⟨y, hy⟩
    · refine Set.mem_biUnion (x := Sum.inl ⟨t, htr⟩) (show _ from ?_) ⟨x, rfl⟩
      exact ht

include hR hs in
/-- The weights separate the region after the flip if they did before and every other tetrahedron
in it lacks a vertex named in `P`. -/
theorem injOn_pointWeight_flip (hinj : Set.InjOn (pointWeight X.quasiRegular) R)
    (hkept : ∀ t ∈ cellsIn X.quasiRegular R, t ∉ Set.range s.tet →
      ∃ p : ↥P, ∀ a, cornerPoint X.quasiRegular t a ≠ s.nameVertex p) :
    Set.InjOn (pointWeight (s.flip ord).quasiRegular) R := by
  have hreg := s.isRegion_flip ord hR hs
  -- a point of a kept tetrahedron and one with the same weights in a new one
  have mixed : ∀ (t : {t : X.tri.Tet // t ∉ Set.range s.tet}) (q : ↥Pᶜ) x y,
      t.1 ∈ cellsIn X.quasiRegular R →
        pointWeight (s.flip ord).quasiRegular (tetMap (s.flip ord).quasiRegular (.inl t) x) =
          pointWeight (s.flip ord).quasiRegular (tetMap (s.flip ord).quasiRegular (.inr q) y) →
        tetMap (s.flip ord).quasiRegular (.inl t) x =
          tetMap (s.flip ord).quasiRegular (.inr q) y := by
    intro t q x y ht h
    obtain ⟨p, hp⟩ := hkept t.1 ht t.2
    obtain ⟨p', z, hz⟩ := s.exists_tetMap_tet_eq ord q y
    rw [s.pointWeight_inl ord t x] at h
    refine (hinj (hR.tetMap_mem ht x) (hz ▸ hR.tetMap_mem (hs p') z) (h.trans ?_) :)
    refine s.pointWeight_flip_eq' ord (p := p) ?_
    rw [← h]
    exact pointWeight_tetMap_of_ne _ hp x
  intro m hm m' hm' h
  obtain ⟨u, hu, x, rfl⟩ := hreg.exists_tetMap_eq hm
  obtain ⟨u', hu', y, rfl⟩ := hreg.exists_tetMap_eq hm'
  rcases u with t | q <;> rcases u' with t' | q'
  · rw [s.pointWeight_inl ord t x, s.pointWeight_inl ord t' y] at h
    exact (hinj (hR.tetMap_mem (t := t.1) hu x) (hR.tetMap_mem (t := t'.1) hu' y) h :)
  · exact mixed t q' x y hu h
  · exact (mixed t' q y x hu' h.symm).symm
  · have hw : weight q (ord q) x = weight q' (ord q') y := funext fun n => by
      have := congrFun h (s.nameVertex n)
      rwa [s.pointWeight_inr ord, s.pointWeight_inr ord,
        s.nameVertex_injective.extend_apply,
        s.nameVertex_injective.extend_apply] at this
    exact congrArg (landing s.order fun p => point X.tri X.quasiRegular.1 (s.tet p))
      (Subtype.ext (congrArg (shift (P := Pᶜ) _) hw))

end SpineCalculus.LinkedTriangulation.FlipSite

end
