/-
The regions of a cut chord surface are chord surfaces.
-/
import Canon.Lemmas.StableMappingClass.Chord.Region
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Regions are surfaces

A region of a system with its stabiliser is a chord surface: its marked points and the chords of a
polygonal refinement that lie in it form finitely many orbits, and its faces are faces of the
refinement.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {S E : Set (Sym2 P)} {R R' : Set P}

namespace IsRegion

/-- An element that maps a region into a region containing the same pair, which is no chord of the
system, preserves it. -/
theorem mem_regionGroup_of_notMem (hA : IsActing H Q) (hS : IsSystem H Q S)
    (hR : IsRegion Q S R) {g : π} (hg : g ∈ H) {a b : P} (hab : a ≠ b) (hS' : s(a, b) ∉ S)
    (ha : a ∈ R) (hb : b ∈ R) (ha' : g • a ∈ R) (hb' : g • b ∈ R) : g ∈ regionGroup H R := by
  have heq : (g • ·) '' R = R := by
    refine (hR.smul hA hS hg).eq_of_pair hR (x := g • a) (y := g • b) ?_ ⟨a, ha, rfl⟩
      ⟨b, hb, rfl⟩ ha' hb' ?_
    · exact fun h => hab (((smul_left_cancel_iff g).mp h))
    · exact fun h => hS' (by simpa using hS.translate_mem _ (H.inv_mem hg) _ h)
  refine ⟨hg, fun x => ⟨fun hx => ?_, fun hx => heq ▸ Set.mem_image_of_mem _ hx⟩⟩
  obtain ⟨y, hy, hxy⟩ := heq.symm ▸ hx
  exact (smul_left_cancel_iff g).mp hxy ▸ hy

omit [LinearOrder P] in
/-- An element that maps a region onto itself is in its group. -/
theorem mem_regionGroup_of_image_eq {g : π} (hg : g ∈ H) (h : (g • ·) '' R = R) :
    g ∈ regionGroup H R := by
  refine ⟨hg, fun x => ⟨fun hx => ?_, fun hx => h ▸ Set.mem_image_of_mem _ hx⟩⟩
  obtain ⟨y, hy, hxy⟩ := h.symm ▸ hx
  exact (smul_left_cancel_iff g).mp hxy ▸ hy

/-- The group of a region acts as on a surface. -/
theorem isActing (hA : IsActing H Q) (hR : IsRegion Q S R) : IsActing (regionGroup H R) R where
  smul_mem _ hg x hx := (hg.2 x).mpr hx
  eq_one_of_smul_eq g hg x hx := hA.eq_one_of_smul_eq g hg.1 x (hR.subset hx)
  eq_one_of_pow_eq_one g hg := hA.eq_one_of_pow_eq_one g hg.1
  between_smul g hg a ha b hb c hc :=
    hA.between_smul g hg.1 a (hR.subset ha) b (hR.subset hb) c (hR.subset hc)

/-- A region has a second point unless the surface has only one. -/
theorem exists_ne (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R) {x z : P}
    (hz : z ∈ Q) (hzx : z ≠ x) (hx : x ∈ R) : ∃ w ∈ R, w ≠ x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  obtain ⟨y, hy, -⟩ := hE.exists_next x (hR.subset hx) z hz hzx
  refine hy.2.2.1 (hcon y (hR.mem_of_unseparated hy.2.1 fun r hr => ?_)).symm
  rw [hcon r hr]
  exact (hy.unseparated hS).symm

/-- Regions with the same first chord at a point are equal. -/
theorem eq_of_isNext (hR : IsRegion Q S R) (hR' : IsRegion Q S R') {x p : P} (h : IsNext R x p)
    (h' : IsNext R' x p) : R = R' := by
  exact hR.eq_of_side hR' h.2.2.1.symm h.2.1 h.1 h'.2.1 h'.1
    (fun z hz k => h.2.2.2 z hz k.rotate) fun z hz k => h'.2.2.2 z hz k.rotate

/-- A point lies in finitely many regions. -/
theorem finite_setOf_mem (hQ : IsSurface H Q) (hS : IsSystem H Q S) {x : P} (hx : x ∈ Q) :
    {R | IsRegion Q S R ∧ x ∈ R}.Finite := by
  by_cases hsub : ∀ z ∈ Q, z = x
  · refine (Set.finite_singleton {x}).subset fun R hR => ?_
    exact Set.Subset.antisymm (fun z hz => hsub z (hR.1.subset hz))
      (Set.singleton_subset_iff.mpr hR.2)
  push Not at hsub
  obtain ⟨z, hz, hzx⟩ := hsub
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  obtain ⟨x', hx', -⟩ := hE.exists_next x hx z hz hzx
  refine (Set.Finite.biUnion ((hS.finite_setOf_mem hQ.toIsActing x).insert x') fun p _ =>
    ?_).subset (s := ⋃ p ∈ insert x' {y | s(x, y) ∈ S}, {R | IsRegion Q S R ∧ IsNext R x p}) ?_
  · refine Set.Subsingleton.finite fun R hR R' hR' => ?_
    exact hR.1.eq_of_isNext hR'.1 hR.2 hR'.2
  · rintro R ⟨hR, hxR⟩
    obtain ⟨w, hw, hwx⟩ := hR.exists_ne hQ hS hz hzx hxR
    obtain ⟨p, hp, hp'⟩ := hR.exists_next hQ hS hxR hw hwx
    refine Set.mem_biUnion ?_ ⟨hR, hp⟩
    exact hp'.elim (fun h => Or.inl (h.right_unique hx')) Or.inr

/-- A region has finitely many orbits of points under its group. -/
theorem finite_orbits (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R) :
    ∃ F : Finset P, ∀ x ∈ R, ∃ k ∈ regionGroup H R, ∃ y ∈ F, k • y = x := by
  classical
  obtain ⟨F, hF⟩ := hQ.finite_orbits
  let B : Set (P × Set P) := {b | b.1 ∈ F ∧ b.1 ∈ Q ∧ IsRegion Q S b.2 ∧ b.1 ∈ b.2 ∧
    ∃ g ∈ H, (g • ·) '' b.2 = R}
  have hB : B.Finite := by
    refine ((F.finite_toSet.subset (s := (↑F : Set P))
      (t := {y | y ∈ F ∧ y ∈ Q}) fun y hy => hy.1).biUnion fun y hy =>
        (finite_setOf_mem hQ hS hy.2).image (Prod.mk y)).subset ?_
    rintro ⟨y, T⟩ ⟨hy, hyQ, hT, hyT, -⟩
    exact Set.mem_biUnion (x := y) ⟨hy, hyQ⟩ ⟨T, ⟨hT, hyT⟩, rfl⟩
  have hex : ∀ b ∈ B, ∃ g ∈ H, (g • ·) '' b.2 = R := fun b hb => hb.2.2.2.2
  choose k hkH hk using hex
  refine ⟨(hB.toFinset.attach).image fun b => k b.1 (hB.mem_toFinset.mp b.2) • b.1.1,
    fun x hx => ?_⟩
  obtain ⟨g, hg, y, hy, rfl⟩ := hF x (hR.subset hx)
  have hyQ : y ∈ Q := by simpa using hQ.smul_mem _ (H.inv_mem hg) _ (hR.subset hx)
  have hT : IsRegion Q S ((g⁻¹ • ·) '' R) := hR.smul hQ.toIsActing hS (H.inv_mem hg)
  have hgT : (g • ·) '' ((g⁻¹ • ·) '' R) = R := by simp [Set.image_image]
  have hb : (y, (g⁻¹ • ·) '' R) ∈ B :=
    ⟨hy, hyQ, hT, ⟨g • y, hx, inv_smul_smul g y⟩, g, hg, hgT⟩
  refine ⟨g * (k _ hb)⁻¹, ?_, k _ hb • y, Finset.mem_image.mpr
    ⟨⟨(y, (g⁻¹ • ·) '' R), hB.mem_toFinset.mpr hb⟩, Finset.mem_attach _ _, rfl⟩, by
      rw [mul_smul, inv_smul_smul]⟩
  refine mem_regionGroup_of_image_eq (H.mul_mem hg (H.inv_mem (hkH _ hb))) ?_
  have h2 : ((k _ hb)⁻¹ • ·) '' R = (g⁻¹ • ·) '' R :=
    calc ((k _ hb)⁻¹ • ·) '' R
        = ((k _ hb)⁻¹ • ·) '' ((k _ hb • ·) '' ((g⁻¹ • ·) '' R)) := by rw [hk _ hb]
      _ = (g⁻¹ • ·) '' R := by simp [Set.image_image]
  calc (fun x => (g * (k _ hb)⁻¹) • x) '' R = (g • ·) '' (((k _ hb)⁻¹ • ·) '' R) := by
        simp [Set.image_image, mul_smul]
    _ = R := by rw [h2, hgT]

/-- In a region each point follows another along a chord of the system or of the boundary. -/
theorem exists_prev (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R) {x w : P}
    (hx : x ∈ R) (hw : w ∈ R) (hne : w ≠ x) :
    ∃ p, IsNext R p x ∧ (IsNext Q p x ∨ s(p, x) ∈ S) := by
  have hA := hR.isActing hQ.toIsActing
  have hnext : ∀ y : R, ∃ p : R, IsNext R y.1 p.1 ∧ (IsNext Q y.1 p.1 ∨ s(y.1, p.1) ∈ S) := by
    intro y
    have ⟨z, hz, hzy⟩ : ∃ z ∈ R, z ≠ y.1 := by
      by_cases h : y.1 = x
      exacts [⟨w, hw, h ▸ hne⟩, ⟨x, hx, Ne.symm h⟩]
    obtain ⟨p, hp, hp'⟩ := hR.exists_next hQ hS y.2 hz hzy
    exact ⟨⟨p, hp.2.1⟩, hp, hp'⟩
  choose f hf hfS using hnext
  have hequi : ∀ g ∈ regionGroup H R, ∀ y z : R, z.1 = g • y.1 → (f z).1 = g • (f y).1 := by
    intro g hg y z hz
    refine (hf z).right_unique ⟨z.2, hA.smul_mem g hg _ (f y).2, ?_, fun r hr hb => ?_⟩
    · rw [hz]
      exact fun h => (hf y).2.2.1 (((smul_left_cancel_iff g).mp h))
    · rw [hz, ← smul_inv_smul g r] at hb
      exact (hf y).2.2.2 _ (hA.smul_mem _ (inv_mem hg) r hr)
        ((hA.between_smul_iff hg y.2 (hA.smul_mem _ (inv_mem hg) r hr) (f y).2).mp hb)
  have hinj : Function.Injective f := fun y z h =>
    Subtype.ext (IsNext.left_unique (hf y) (by rw [h]; exact hf z))
  obtain ⟨F, hF⟩ := hR.finite_orbits hQ hS
  choose g hg y hy hgy using hF
  obtain ⟨i, j, hij, hyij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨y _ (f^[n] ⟨x, hx⟩).2, hy _ _⟩ : F))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hyij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hyy := congrArg Subtype.val hyij
  simp only at hyy
  obtain ⟨k, hk, hkeq⟩ : ∃ k ∈ regionGroup H R,
      (f^[i] ⟨x, hx⟩).1 = k • (f^[i + n + 1] ⟨x, hx⟩).1 := by
    refine ⟨g _ (f^[i] ⟨x, hx⟩).2 * (g _ (f^[i + n + 1] ⟨x, hx⟩).2)⁻¹,
      mul_mem (hg _ _) (inv_mem (hg _ _)), ?_⟩
    rw [mul_smul, inv_smul_eq_iff.mpr (hgy _ (f^[i + n + 1] ⟨x, hx⟩).2).symm, ← hyy, hgy]
  have hback : x = k • (f^[n + 1] ⟨x, hx⟩).1 := by
    clear hyy hyij hlt hij
    induction i with
    | zero => simpa using hkeq
    | succ i ih =>
      refine ih ?_
      rw [show i + 1 + n + 1 = (i + n + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at hkeq
      let z : R := ⟨k • (f^[i + n + 1] ⟨x, hx⟩).1, hA.smul_mem k hk _ (f^[i + n + 1] ⟨x, hx⟩).2⟩
      exact congrArg Subtype.val (hinj (Subtype.ext
        (hkeq.trans (hequi k hk (f^[i + n + 1] ⟨x, hx⟩) z rfl).symm) : f _ = f z))
  let u : R := ⟨k • (f^[n] ⟨x, hx⟩).1, hA.smul_mem k hk _ (f^[n] ⟨x, hx⟩).2⟩
  have hu : (f u).1 = x := by
    rw [hequi k hk _ u rfl, ← Function.iterate_succ_apply' f]
    exact hback.symm
  exact ⟨u.1, hu ▸ hf u, hu ▸ hfS u⟩

/-- A chord of a polygonal refinement that ends outside a region hides nothing in it. -/
theorem face_subset (hR : IsRegion Q S R) (hE : IsSystem H Q E) (hSE : S ⊆ E) {x y : P}
    (hx : x ∈ R) (hy : y ∈ R) :
    face R {c ∈ E | ∀ z ∈ c, z ∈ R} x y ⊆ face Q E x y := by
  refine fun z hz => ⟨hR.subset hz.1, hz.2.1, fun u v huv hu => ?_⟩
  by_cases huvR : u ∈ R ∧ v ∈ R
  · refine hz.2.2 u v ⟨huv, fun w hw => ?_⟩ hu
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    exacts [huvR.1, huvR.2]
  have hzxy := hz.2.1
  have key : ∀ w, (w = u ∨ w = v) → w ∉ R → ∃ p q, s(p, q) ∈ S ∧ Between p w q ∧
      ∀ r ∈ R, r = p ∨ r = q ∨ Between q r p := by
    intro w hw hwR
    obtain ⟨r, hr, hns⟩ : ∃ r ∈ R, ¬Unseparated S w r := by
      by_contra hcon
      push Not at hcon
      refine hwR (hR.mem_of_unseparated ?_ hcon)
      rcases hw with rfl | rfl
      exacts [hE.mem w v huv, hE.mem_right huv]
    rw [Unseparated] at hns
    push Not at hns
    obtain ⟨c, hc, hcr⟩ := hns
    induction c using Sym2.ind with
    | h p q =>
      have hside : ∀ s ∈ R, ¬Linked p q r s :=
        fun s hs k => hR.unseparated hr hs _ hc (crosses_mk.mpr k)
      rcases crosses_mk.mp hcr with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
      · refine ⟨p, q, hc, k₁, fun s hs => ?_⟩
        have := hside s hs
        clear hR hE hSE hz huv hu hzxy huvR hcr hc hside
        grind (splits := 30) [Linked, Between]
      · refine ⟨q, p, Sym2.eq_swap ▸ hc, k₂, fun s hs => ?_⟩
        have := hside s hs
        clear hR hE hSE hz huv hu hzxy huvR hcr hc hside
        grind (splits := 30) [Linked, Between]
  rw [not_and_or] at huvR
  obtain ⟨p, q, hpq, hside, hw⟩ : ∃ p q, s(p, q) ∈ S ∧
      (∀ r ∈ R, r = p ∨ r = q ∨ Between q r p) ∧ (Between p u q ∨ Between p v q) := by
    rcases huvR with h | h
    · obtain ⟨p, q, h1, h2, h3⟩ := key u (Or.inl rfl) h
      exact ⟨p, q, h1, h3, Or.inl h2⟩
    · obtain ⟨p, q, h1, h2, h3⟩ := key v (Or.inr rfl) h
      exact ⟨p, q, h1, h3, Or.inr h2⟩
  have := hside x hx
  have := hside y hy
  have := hside z hz.1
  have := hE.not_linked huv (hSE hpq)
  clear hside key huvR hz
  grind (splits := 30) [Linked, Between]

end IsRegion

/-- The chords of a system that lie in a region form finitely many orbits under its group. -/
theorem IsRegion.isSystem_inter (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R)
    (hE : IsSystem H Q E) : IsSystem (regionGroup H R) R {c ∈ E | ∀ z ∈ c, z ∈ R} where
  mem x y h := h.2 x (Sym2.mem_mk_left x y)
  ne x y h := hE.ne x y h.1
  not_crosses c hc d hd := hE.not_crosses c hc.1 d hd.1
  translate_mem g hg c hc := by
    refine ⟨hE.translate_mem g hg.1 c hc.1, fun z hz => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hz
    exact (hg.2 a).mpr (hc.2 a ha)
  finite_orbits := by
    classical
    obtain ⟨F, hF⟩ := hR.finite_orbits hQ hS
    have hK : (⋃ y ∈ F, (fun z => s(y, z)) '' {z | s(y, z) ∈ E}).Finite :=
      F.finite_toSet.biUnion fun y _ => (hE.finite_setOf_mem hQ.toIsActing y).image _
    refine ⟨hK.toFinset, fun c hc => ?_⟩
    induction c using Sym2.ind with
    | h a b =>
      obtain ⟨k, hk, y, hy, rfl⟩ := hF a (hc.2 a (Sym2.mem_mk_left a b))
      refine ⟨k, hk, s(y, k⁻¹ • b), hK.mem_toFinset.mpr (Set.mem_biUnion hy ⟨_, ?_, rfl⟩),
        by simp⟩
      simpa using hE.translate_mem k⁻¹ (H.inv_mem hk.1) _ hc.1

/-- The chords of a polygonal refinement that lie in a region form a polygonal system of it. -/
theorem IsRegion.isPolygonal_inter (hQ : IsSurface H Q) (hS : IsSystem H Q S)
    (hR : IsRegion Q S R) (hE : IsPolygonal H Q E) (hSE : S ⊆ E) :
    IsPolygonal (regionGroup H R) R {c ∈ E | ∀ z ∈ c, z ∈ R} := by
  have hnext : ∀ x y, x ≠ y → (IsNext Q x y ∨ s(x, y) ∈ S) → x ∈ Q → y ∈ Q → s(x, y) ∈ E := by
    intro x y hxy h hx hy
    rcases h with h | h
    · obtain ⟨y', hy', hmem⟩ := hE.exists_next x hx y hy hxy.symm
      exact h.right_unique hy' ▸ hmem
    · exact hSE h
  have hmem : ∀ x y : P, x ∈ R → y ∈ R → ∀ z ∈ s(x, y), z ∈ R := by
    intro x y hx hy z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    exacts [hx, hy]
  refine { hR.isSystem_inter hQ hS hE.toIsSystem with
    exists_next := fun x hx z hz hzx => ?_
    exists_prev := fun x hx z hz hzx => ?_
    finite_crosses := fun x hx y hy =>
      (hE.finite_crosses x (hR.subset hx) y (hR.subset hy)).subset fun c hc => ⟨hc.1.1, hc.2⟩
    finite_face := fun x y hxy => (hE.finite_face x y hxy.1).subset
      (hR.face_subset hE.toIsSystem hSE (hxy.2 x (Sym2.mem_mk_left x y))
        (hxy.2 y (Sym2.mem_mk_right x y))) }
  · obtain ⟨y, hy, hy'⟩ := hR.exists_next hQ hS hx hz hzx
    exact ⟨y, hy, hnext x y hy.2.2.1 hy' (hR.subset hx) (hR.subset hy.2.1), hmem x y hx hy.2.1⟩
  · obtain ⟨y, hy, hy'⟩ := hR.exists_prev hQ hS hx hz hzx
    exact ⟨y, hy, hnext y x hy.2.2.1 hy' (hR.subset hy.1) (hR.subset hx), hmem y x hy.1 hx⟩

/-- A region of a system that extends to a polygonal one is a surface. -/
theorem IsRegion.isSurface (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R)
    (hE : IsPolygonal H Q E) (hSE : S ⊆ E) : IsSurface (regionGroup H R) R := by
  refine { hR.isActing hQ.toIsActing with
    nonempty := ?_
    finite_orbits := hR.finite_orbits hQ hS
    exists_polygonal := ⟨_, hR.isPolygonal_inter hQ hS hE hSE⟩ }
  obtain ⟨x, hx⟩ := hQ.nonempty
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty] at hcon
  obtain ⟨R', hR', hxR'⟩ := exists_isRegion_mem hQ hS hx
  have h := hR.eq_of_subset hR'.prop (hcon ▸ Set.empty_subset R')
  rw [← h, hcon] at hxR'
  exact hxR'

end StableMappingClass.Chord
