/-
The rays passed by a small path of the truncation surface.
-/
import Canon.Lemmas.RefinedNotions.PeripheralHomology.Rays
import Canon.Lemmas.SingularCohomology.SmallCocycle
import Canon.Lemmas.SpineCalculus.Peripheral.Slide
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Small paths as differences of rays

A point of a truncation triangle that is near the centre, a midpoint or a corner has the ray from
the centre to that dot as its place.  Along a path near dots of one kind the difference of the
places at the ends is, modulo the gluing of half sides, independent of the triangles in which the
ends are read and of the kind.  So it is a cochain on small paths, and it is a cocycle on small
triangles.

## Main definitions

* `RefinedNotions.PeripheralHomology.placeCochain`: the difference of the places at the ends.

## Main results

* `RefinedNotions.PeripheralHomology.placeCochain_apply`: it can be read near dots of any one kind.
* `RefinedNotions.PeripheralHomology.isVanishingOnSmall_placeCochain`: it is a cocycle on small
  triangles.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus AlgebraicTopology
open CategoryTheory Opposite Finset Equiv Topology

universe u

namespace RefinedNotions.PeripheralHomology

/-- The point `x` is near a dot of the triangle at `a`: its centre, for `k = 0` and `b = a`, the
midpoint of its side opposite to `b`, for `k = 1`, or its corner at `b`, for `k = 2`. -/
def IsNearDot (k : Fin 3) (a b : Fin 4) (x : trianglePoints a) : Prop :=
  ![b = a ∧ ∀ d, 0 < x.1 d, b ≠ a ∧ ∀ d, d ≠ b → x.1 b < x.1 d,
    b ≠ a ∧ ∀ d, d ≠ a → d ≠ b → x.1 d < x.1 b] k

/-- A point is near at most one dot of a kind. -/
theorem IsNearDot.unique {k : Fin 3} {a b b' : Fin 4} {x : trianglePoints a}
    (h : IsNearDot k a b x) (h' : IsNearDot k a b' x) : b = b' := by
  fin_cases k
  · exact h.1.trans h'.1.symm
  · by_contra hne
    exact lt_asymm (h.2 b' (Ne.symm hne)) (h'.2 b hne)
  · by_contra hne
    exact lt_asymm (h.2 b' h'.1 (Ne.symm hne)) (h'.2 b h.1 hne)

/-- The points near a dot are open. -/
theorem isOpen_isNearDot (k : Fin 3) (a b : Fin 4) :
    IsOpen {x : trianglePoints a | IsNearDot k a b x} := by
  have hc : ∀ d, Continuous fun x : trianglePoints a => x.1 d := fun d =>
    (continuous_apply d).comp continuous_subtype_val
  have hall : ∀ p : Fin 4 → trianglePoints a → Prop, (∀ d, IsOpen {x | p d x}) →
      IsOpen {x | ∀ d, p d x} := fun p hp => by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite hp
  have himp : ∀ (q : Prop) (p : trianglePoints a → Prop), IsOpen {x | p x} →
      IsOpen {x | q → p x} := fun q p hp => by
    by_cases hq : q <;> simp [hq, hp]
  fin_cases k
  · exact isOpen_const.and (hall _ fun d => isOpen_lt continuous_const (hc d))
  · exact isOpen_const.and (hall _ fun d => himp _ _ (isOpen_lt (hc b) (hc d)))
  · exact isOpen_const.and (hall _ fun d => himp _ _ (himp _ _ (isOpen_lt (hc d) (hc b))))

/-- On glued sides the dots near a point are glued; a point of a side is near no centre, near no
midpoint but that of the side, and near no corner off the side. -/
theorem IsNearDot.map {k : Fin 3} {a b i : Fin 4} {x : trianglePoints a} (h : IsNearDot k a b x)
    (g : Perm (Fin 4)) (y : trianglePoints (g a)) (h0 : x.1 i = 0) (hy : y.1 = x.1 ∘ g.symm) :
    IsNearDot k (g a) (g b) y ∧ k ≠ 0 ∧ (k = 1 → b = i) ∧ (k = 2 → b ≠ i) := by
  have hy' : ∀ d, y.1 (g d) = x.1 d := fun d => by simp [hy]
  fin_cases k
  · exact absurd h0 (h.2 i).ne'
  · refine ⟨⟨g.injective.ne h.1, fun d hd => ?_⟩, by decide, fun _ => ?_,
      fun e => absurd e (by decide)⟩
    · obtain ⟨d, rfl⟩ := g.surjective d
      rw [hy', hy']
      exact h.2 d fun e => hd (by rw [e])
    · by_contra hne
      have := h.2 i (Ne.symm hne)
      rw [h0] at this
      exact absurd (x.2.1.1 b) (not_le.2 this)
  · refine ⟨⟨g.injective.ne h.1, fun d hda hdb => ?_⟩, by decide, fun e => absurd e (by decide),
      fun _ => ?_⟩
    · obtain ⟨d, rfl⟩ := g.surjective d
      rw [hy', hy']
      exact h.2 d (fun e => hda (by rw [e])) fun e => hdb (by rw [e])
    · rintro rfl
      obtain ⟨d, hda, hdb⟩ : ∃ d, d ≠ a ∧ d ≠ b := by
        have := h.1
        clear * -
        revert a b
        decide
      have := h.2 d hda hdb
      rw [h0] at this
      exact absurd (x.2.1.1 d) (not_le.2 this)

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The points near dots of a kind. -/
theorem mem_nearSet_iff {k : Fin 3} {p : SurfacePoint T} :
    p ∈ nearSet T k ↔ ∃ b, IsNearDot k p.1.2 b p.2 := by
  fin_cases k
  · exact ⟨fun ⟨_, h, _⟩ => ⟨_, rfl, h⟩, fun ⟨_, _, h⟩ => ⟨_, h, rfl⟩⟩
  · exact ⟨fun ⟨_, b, h, _⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ⟨_, b, h, rfl⟩⟩
  · exact ⟨fun ⟨_, b, h, _⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ⟨_, b, h, rfl⟩⟩

variable (T) in
/-- A ray modulo the gluing of half sides. -/
def rayClass (r : Ray T) : (Ray T →₀ ℤ) ⧸ rayRelations T :=
  (rayRelations T).mkQ (Finsupp.single r 1)

/-- The two readings of half a glued side agree. -/
theorem rayClass_sub_gluing (t : T.Tet) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : rayClass T (.inr (t, a, c)) - rayClass T (.inl (t, a, b)) =
      rayClass T (.inr ((T.neighbourSide t b).1, T.gluingPerm t b a, T.gluingPerm t b c)) -
        rayClass T (.inl ((T.neighbourSide t b).1, T.gluingPerm t b a, T.gluingPerm t b b)) := by
  obtain ⟨π, rfl, rfl, rfl⟩ : ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b ∧ π 2 = c := by
    revert hac hab hbc
    clear * -
    revert a b c
    decide +kernel
  have h : (rayRelations T).mkQ (halfRay T (t, π)) =
      (rayRelations T).mkQ (halfRay T (acrossSide T (t, π))) :=
    (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨_, rfl⟩)
  rw [halfRay, halfRay, map_sub, map_sub] at h
  exact h

variable (T) in
/-- The ray from the centre of the triangle at `a` to a dot of the kind `k`. -/
def dotClass (k : Fin 3) (t : T.Tet) (a b : Fin 4) : (Ray T →₀ ℤ) ⧸ rayRelations T :=
  ![0, rayClass T (.inl (t, a, b)), rayClass T (.inr (t, a, b))] k

open Classical in
/-- The ray to the dot of the kind `k` that a point is near; zero where there is none. -/
def place (k : Fin 3) (p : SurfacePoint T) : (Ray T →₀ ℤ) ⧸ rayRelations T :=
  if h : ∃ b, IsNearDot k p.1.2 b p.2 then dotClass T k p.1.1 p.1.2 h.choose else 0

/-- The place of a point near a dot. -/
theorem place_eq {k : Fin 3} {p : SurfacePoint T} {b : Fin 4} (h : IsNearDot k p.1.2 b p.2) :
    place k p = dotClass T k p.1.1 p.1.2 b := by
  have he : ∃ b, IsNearDot k p.1.2 b p.2 := ⟨b, h⟩
  rw [place, dif_pos he, he.choose_spec.unique h]

/-- **The kinds agree up to a constant.** The difference of the places of two kinds does not depend
on the triangle in which a point is read. -/
theorem place_sub_place_eq {j k : Fin 3} {p p' : SurfacePoint T}
    (h : surfaceMap T p = surfaceMap T p') (hj : p ∈ nearSet T j) (hk : p ∈ nearSet T k) :
    place j p - place k p = place j p' - place k p' := by
  classical
  let F : SurfacePoint T → Option ((Ray T →₀ ℤ) ⧸ rayRelations T) := fun q =>
    if q ∈ nearSet T j ∧ q ∈ nearSet T k then some (place j q - place k q) else none
  have hF : F p = F p' := by
    refine eq_of_surfaceMap_eq F ?_ h
    intro f a x y ha h0 hy
    have hxy : surfaceMap T ⟨((T.side (f, false)).1, a), x⟩ =
        surfaceMap T ⟨((T.side (f, true)).1, T.perm f a), y⟩ := surfaceMap_glue f a x y h0 hy
    simp only [F, (slide_eq_of_surfaceMap_eq j hxy).1, (slide_eq_of_surfaceMap_eq k hxy).1]
    by_cases hn : (⟨((T.side (f, true)).1, T.perm f a), y⟩ : SurfacePoint T) ∈ nearSet T j ∧
      (⟨((T.side (f, true)).1, T.perm f a), y⟩ : SurfacePoint T) ∈ nearSet T k
    swap
    · rw [if_neg hn, if_neg hn]
    rw [if_pos hn, if_pos hn]
    refine congrArg some ?_
    obtain ⟨b, hb⟩ := mem_nearSet_iff.1 ((slide_eq_of_surfaceMap_eq j hxy).1.2 hn.1)
    obtain ⟨c, hc⟩ := mem_nearSet_iff.1 ((slide_eq_of_surfaceMap_eq k hxy).1.2 hn.2)
    obtain ⟨hb', hj0, hj1, hj2⟩ := hb.map (T.perm f) y h0 hy
    obtain ⟨hc', hk0, hk1, hk2⟩ := hc.map (T.perm f) y h0 hy
    rw [place_eq hb, place_eq hc, place_eq (p := ⟨((T.side (f, true)).1, T.perm f a), y⟩) hb',
      place_eq (p := ⟨((T.side (f, true)).1, T.perm f a), y⟩) hc']
    have key : ∀ c, a ≠ c → (T.side (f, false)).2 ≠ c →
        dotClass T 2 (T.side (f, false)).1 a c -
            dotClass T 1 (T.side (f, false)).1 a (T.side (f, false)).2 =
          dotClass T 2 (T.side (f, true)).1 (T.perm f a) (T.perm f c) -
            dotClass T 1 (T.side (f, true)).1 (T.perm f a) (T.perm f (T.side (f, false)).2) :=
      fun c hac hic => by
        have := rayClass_sub_gluing (T.side (f, false)).1 ha hac hic
        rwa [neighbourSide_side_false, gluingPerm_side_false] at this
    fin_cases j
    · exact absurd rfl hj0
    · fin_cases k
      · exact absurd rfl hk0
      · obtain rfl := hb.unique hc
        rw [sub_self, sub_self]
      · obtain rfl := hj1 rfl
        rw [← neg_sub, ← neg_sub (dotClass T _ (T.side (f, true)).1 _ (T.perm f c))]
        exact congrArg Neg.neg (key c (Ne.symm hc.1) (Ne.symm (hk2 rfl)))
    · fin_cases k
      · exact absurd rfl hk0
      · obtain rfl := hk1 rfl
        exact key b (Ne.symm hb.1) (Ne.symm (hj2 rfl))
      · obtain rfl := hb.unique hc
        rw [sub_self, sub_self]
  have hj' := (slide_eq_of_surfaceMap_eq j h).1.1 hj
  have hk' := (slide_eq_of_surfaceMap_eq k h).1.1 hk
  simp only [F, if_pos (And.intro hj hk), if_pos (And.intro hj' hk'), Option.some.injEq] at hF
  exact hF

/-- Near dots of two kinds the difference of the places is locally constant. -/
theorem isLocallyConstant_place_sub_place (j k : Fin 3) :
    IsLocallyConstant fun p : (nearSet T j ∩ nearSet T k : Set (SurfacePoint T)) =>
      place j p.1 - place k p.1 := by
  refine (IsLocallyConstant.iff_exists_open _).2 ?_
  rintro ⟨⟨z, x⟩, hj, hk⟩
  obtain ⟨b, hb⟩ := mem_nearSet_iff.1 hj
  obtain ⟨c, hc⟩ := mem_nearSet_iff.1 hk
  have hmk : IsOpenMap (@Sigma.mk (T.Tet × Fin 4) (fun e => trianglePoints e.2) z) :=
    isOpenMap_sigmaMk
  refine ⟨Subtype.val ⁻¹' (Sigma.mk z '' {x | IsNearDot j z.2 b x ∧ IsNearDot k z.2 c x}),
    (hmk _ ((isOpen_isNearDot j z.2 b).and (isOpen_isNearDot k z.2 c))).preimage
      continuous_subtype_val, ⟨x, ⟨hb, hc⟩, rfl⟩, ?_⟩
  rintro ⟨_, _⟩ ⟨x', ⟨hb', hc'⟩, rfl⟩
  rw [place_eq (p := ⟨z, x⟩) hb, place_eq (p := ⟨z, x⟩) hc, place_eq (p := ⟨z, x'⟩) hb',
    place_eq (p := ⟨z, x'⟩) hc']

/-- **Along a path** near dots of two kinds the difference of the places is constant. -/
theorem place_sub_place_eq_of_path [T2Space M] {j k : Fin 3} (e : C(stdSimplex ℝ (Fin 2), M))
    (hj : ∀ s, e s ∈ surfaceMap T '' nearSet T j) (hk : ∀ s, e s ∈ surfaceMap T '' nearSet T k)
    {s s' : stdSimplex ℝ (Fin 2)} {p p' : SurfacePoint T} (hp : surfaceMap T p = e s)
    (hp' : surfaceMap T p' = e s') : place j p - place k p = place j p' - place k p' := by
  have hn : ∀ {s q}, surfaceMap T q = e s → q ∈ nearSet T j ∩ nearSet T k := fun {s q} hq => by
    obtain ⟨r, hr, hrs⟩ := hj s
    obtain ⟨r', hr', hrs'⟩ := hk s
    exact ⟨(slide_eq_of_surfaceMap_eq j (hrs.trans hq.symm)).1.1 hr,
      (slide_eq_of_surfaceMap_eq k (hrs'.trans hq.symm)).1.1 hr'⟩
  choose rep _ hrep using hj
  let K : Set (stdSimplex ℝ (Fin 2) × SurfacePoint T) := {w | surfaceMap T w.2 = e w.1}
  have hK : IsCompact K := (isClosed_eq ((surfaceMap T).continuous.comp continuous_snd)
    (e.continuous.comp continuous_fst)).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hπ : IsQuotientMap fun w : K => w.1.1 := by
    have hc : Continuous fun w : K => w.1.1 := by fun_prop
    exact hc.isClosedMap.isQuotientMap hc fun s => ⟨⟨(s, rep s), hrep s⟩, rfl⟩
  have hloc : IsLocallyConstant fun s => place j (rep s) - place k (rep s) := fun V => by
    rw [← hπ.isOpen_preimage]
    have h := (isLocallyConstant_place_sub_place (T := T) j k).comp_continuous
      (f := fun w : K => ⟨w.1.2, hn w.2⟩) (by fun_prop) V
    convert h using 1
    ext w
    exact iff_of_eq (congrArg (· ∈ V) (place_sub_place_eq ((hrep w.1.1).trans w.2.symm)
      (hn (hrep w.1.1)).1 (hn (hrep w.1.1)).2))
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  rw [place_sub_place_eq (hp.trans (hrep s).symm) (hn hp).1 (hn hp).2,
    place_sub_place_eq (hp'.trans (hrep s').symm) (hn hp').1 (hn hp').2]
  exact hloc.apply_eq_of_preconnectedSpace s s'

variable (T) in
open Classical in
/-- The place of a point of the surface, read in one of the triangles that contain it. -/
def placeAt (k : Fin 3) (y : M) : (Ray T →₀ ℤ) ⧸ rayRelations T :=
  if h : ∃ p : SurfacePoint T, surfaceMap T p = y then place k h.choose else 0

variable (T) in
/-- The cover of the surface by the points near centres, midpoints and corners. -/
def nearCover : Set (Set T.truncationSurface) :=
  Set.range fun k => Subtype.val ⁻¹' (surfaceMap T '' nearSet T k)

/-- The cover is open. -/
theorem iUnion_interior_nearCover [T2Space M] (hI : ∀ t a, T.ideal t a) :
    ⋃ V ∈ nearCover T, interior V = Set.univ := by
  have hopen : ∀ k, IsOpen (Subtype.val ⁻¹' (surfaceMap T '' nearSet T k) :
      Set T.truncationSurface) := fun k => by
    have he : (Subtype.val ⁻¹' (surfaceMap T '' nearSet T k) : Set T.truncationSurface) =
        (Subtype.val ⁻¹' (surfaceMap T '' (nearSet T k)ᶜ))ᶜ := by
      refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
      · rintro ⟨p, hp, hpy⟩ ⟨p', hp', hpy'⟩
        exact hp' ((slide_eq_of_surfaceMap_eq k (hpy.trans hpy'.symm)).1.1 hp)
      · obtain ⟨p, hp⟩ := (range_surfaceMap hI).ge y.2
        exact ⟨p, by_contra fun hn => hy ⟨p, hn, hp⟩, hp⟩
    rw [he]
    exact (((isClosedMap_surfaceMap (T := T)) _ (isOpen_nearSet k).isClosed_compl).preimage
      continuous_subtype_val).isOpen_compl
  refine Set.eq_univ_iff_forall.2 fun y => ?_
  obtain ⟨p, hp⟩ := (range_surfaceMap hI).ge y.2
  obtain ⟨k, q, hq⟩ := exists_isTarget p.1.2 p.2
  refine Set.mem_biUnion ⟨k, rfl⟩ ?_
  rw [(hopen k).interior_eq]
  exact ⟨p, ⟨q, hq⟩, hp⟩

variable (T) in
open Classical in
/-- The difference of the places at the ends of a small path of the surface. -/
def placeCochain : singularCochain T.truncationSurface ((Ray T →₀ ℤ) ⧸ rayRelations T) 1 :=
  fun e => if h : ∃ k, ∀ s, (SingularSimplex.toMap e s).1 ∈ surfaceMap T '' nearSet T k then
    placeAt T h.choose (SingularSimplex.toMap e (stdSimplex.vertex 0)) -
      placeAt T h.choose (SingularSimplex.toMap e (stdSimplex.vertex 1)) else 0

/-- The difference of the places on a path near dots of any one kind. -/
theorem placeCochain_apply [T2Space M] {k : Fin 3}
    {e : (TopCat.toSSet.obj (TopCat.of T.truncationSurface)).obj (op (SimplexCategory.mk 1))}
    (h : ∀ s, (SingularSimplex.toMap e s).1 ∈ surfaceMap T '' nearSet T k) :
    placeCochain T e = placeAt T k (SingularSimplex.toMap e (stdSimplex.vertex 0)) -
      placeAt T k (SingularSimplex.toMap e (stdSimplex.vertex 1)) := by
  have he : ∃ k, ∀ s, (SingularSimplex.toMap e s).1 ∈ surfaceMap T '' nearSet T k := ⟨k, h⟩
  have hr : ∀ s, ∃ p, surfaceMap T p = (SingularSimplex.toMap e s).1 := fun s =>
    (h s).imp fun _ => And.right
  rw [placeCochain, dif_pos he, sub_eq_sub_iff_sub_eq_sub]
  simp only [placeAt, dif_pos (hr _)]
  exact place_sub_place_eq_of_path ((⟨Subtype.val, continuous_subtype_val⟩ :
    C(T.truncationSurface, M)).comp (SingularSimplex.toMap e)) he.choose_spec h
    (hr (stdSimplex.vertex 0)).choose_spec (hr (stdSimplex.vertex 1)).choose_spec

/-- **The differences of the places are a cocycle** on small triangles. -/
theorem isVanishingOnSmall_placeCochain [T2Space M] : IsVanishingOnSmall (nearCover T)
    (singularCoboundary ℤ T.truncationSurface ((Ray T →₀ ℤ) ⧸ rayRelations T) 1
      (placeCochain T)) := by
  rintro σ ⟨_, ⟨k, rfl⟩, hσ⟩
  have hs : ∀ s, (SingularSimplex.toMap σ s).1 ∈ surfaceMap T '' nearSet T k := fun s => hσ ⟨s, rfl⟩
  have hd : ∀ i s, SingularSimplex.toMap ((TopCat.toSSet.obj
      (TopCat.of T.truncationSurface)).δ i σ) s =
        SingularSimplex.toMap σ (stdSimplex.map i.succAbove s) := fun i s => by
    conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap,
      SingularSimplex.toMap_ofMap]
    rfl
  have h : ∀ i : Fin 3, placeCochain T
      ((TopCat.toSSet.obj (TopCat.of T.truncationSurface)).δ i σ) =
        placeAt T k (SingularSimplex.toMap σ (stdSimplex.vertex (i.succAbove 0))) -
          placeAt T k (SingularSimplex.toMap σ (stdSimplex.vertex (i.succAbove 1))) := fun i => by
    rw [placeCochain_apply (k := k) fun s => (hd i s).symm ▸ hs _, hd, hd, stdSimplex.map_vertex,
      stdSimplex.map_vertex]
  refine (Fin.sum_univ_three _).trans ?_
  rw [h, h, h, show (0 : Fin 3).succAbove (0 : Fin 2) = 1 by decide,
    show (0 : Fin 3).succAbove (1 : Fin 2) = 2 by decide,
    show (1 : Fin 3).succAbove (0 : Fin 2) = 0 by decide,
    show (1 : Fin 3).succAbove (1 : Fin 2) = 2 by decide,
    show (2 : Fin 3).succAbove (0 : Fin 2) = 0 by decide,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide]
  simp

end RefinedNotions.PeripheralHomology

end
