import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.LuneStep

/-!
# Lune moves

The invariance of the state sum of modified 6j-symbols is proved on bare complexes of tetrahedra,
where a lune move `SpineCalculus.TetComplex.Lune` only names the cells of the two complexes. An
official lune H-move `SpineCalculus.LuneHMove` between H-triangulations of a 3-manifold moreover
presses the two new tetrahedra flat inside the manifold. The two agree: an official lune H-move is
the same as a lune move of the complexes together with such a crushing along the kept tetrahedra.
-/

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus
open Equiv (Perm)
open scoped Manifold

noncomputable section

namespace Published3.Links.LuneMove

section Gluing

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)

include hT in
/-- The map that glues two sides is fixed by the points at the corners. -/
theorem gluingPerm_eq_of_cornerPoint {t u : T.Tet} {a b : Fin 4} (h : T.neighbourSide t a = (u, b))
    (φ : Perm (Fin 4)) (ha : φ a = b)
    (hφ : ∀ v, v ≠ a → cornerPoint hT u (φ v) = cornerPoint hT t v) : T.gluingPerm t a = φ := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  refine Equiv.ext fun v => ?_
  rcases eq_or_ne v a with rfl | hv
  · rw [gluingPerm_apply_self, ha]
  · exact cornerPoint_injective hT _ ((cornerPoint_neighbourSide hT hv).trans (hφ v hv).symm)

/-- Edges glued across a side are one edge. -/
theorem edgeOf_neighbourSide {t : T.Tet} {a c b : Fin 4} (hac : a ≠ c) (ha : a ≠ b) (hc : c ≠ b) :
    edgeOf T (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c) =
      edgeOf T t a c := by
  rw [edgeOf_eq_joinEdge hac, edgeOf_eq_joinEdge ((T.gluingPerm t b).injective.ne hac),
    T.joinEdge_neighbourSide hac ha hc]

include hT in
/-- Two ends of one edge at one point are the same end. -/
theorem vertexAt_eq_of_edgeOf_eq {x y : T.Corner}
    (he : edgeOf T x.1.1 x.1.2.1 x.1.2.2 = edgeOf T y.1.1 y.1.2.1 y.1.2.2)
    (hp : cornerPoint hT x.1.1 x.1.2.1 = cornerPoint hT y.1.1 y.1.2.1) :
    T.vertexAt x = T.vertexAt y := by
  let P : T.CuspVertex → M := Quot.lift (fun x : T.Corner => cornerPoint hT x.1.1 x.1.2.1) (by
    rintro x y ⟨f, ht, ha, -, hy⟩
    simp only [hy, cornerPoint_perm hT f ha, ht])
  rw [edgeOf_eq x.2, edgeOf_eq y.2] at he
  rcases CuspVertex.eq_or_opposite (v := T.vertexAt y) (w := T.vertexAt x) he.symm with h | h
  · exact h
  · have := congrArg P h
    exact absurd (cornerPoint_injective hT _ (hp.symm.trans this)) y.2

end Gluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)}

/-- A lune move of the complexes and a crushing along the kept tetrahedra are an official lune
H-move. -/
theorem exists_luneHMove (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') (N : (toTetComplex H' hπ').Lune (toTetComplex H hπ))
    (hN : ∀ t, π' (N.tet (.inl t)) = π t)
    (hcrush : CrushesTo H'.tri H.tri fun t => N.tet (.inl t)) :
    ∃ m : LuneHMove H H', ∀ t, (m.keep t).1 = N.tet (.inl t) := by
  classical
  have hT := H.quasiRegular
  have hT' := H'.quasiRegular
  let ν : Perm (Fin 4) := Equiv.swap 1 2
  let pillow : Fin 2 → H'.tri.Tet := fun j => N.tet (.inr j)
  let old : H.tri.Tet → H'.tri.Tet := fun t => N.tet (.inl t)
  let label : Fin 2 → Perm (Fin 4) := fun j => π' (pillow j) * N.order j * ν
  -- the cells of the new tetrahedra
  have hpoint : ∀ j v, cornerVertex H' (pillow j) (label j v) = N.point (ν v) :=
    fun j v => N.vertex_old j (ν v)
  have hnewFace : ∀ j v, faceAt H'.tri (pillow j, label j v) =
      N.face (TetComplex.luneFace N.outer j (ν v)) := fun j v => N.face_old j (ν v)
  have hnewEdge : ∀ j a b, ν a < ν b → edgeOf H'.tri (pillow j) (label j a) (label j b) =
      N.edge (TetComplex.luneEdge N.rim j (ν a) (ν b)) := fun j a b h => N.edge_old j _ _ h
  -- the cells of the kept tetrahedra
  have hcorner : ∀ t a, cornerVertex H t a = N.vertexMap (cornerVertex H' (old t) a) := by
    intro t a
    have h : cornerVertex H t (π t ((π t).symm a)) =
      N.vertexMap (cornerVertex H' (old t) (π' (old t) ((π t).symm a))) :=
        N.vertex_kept t ((π t).symm a)
    rwa [hN, Equiv.apply_symm_apply] at h
  have hcorner' : ∀ {t u a b}, cornerPoint hT t a = cornerPoint hT u b ↔
      cornerPoint hT' (old t) a = cornerPoint hT' (old u) b := by
    intro t u a b
    have h := N.vertexMap.injective.eq_iff (a := cornerVertex H' (old t) a)
      (b := cornerVertex H' (old u) b)
    rw [← hcorner, ← hcorner] at h
    exact Subtype.ext_iff.symm.trans (h.trans Subtype.ext_iff)
  have hface : ∀ t a, ∃ x, faceAt H'.tri (old t, a) = N.face (.inl x) ∧
      faceAt H.tri (t, a) = Sum.elim id N.outer x := by
    intro t a
    obtain ⟨x, hx, hx'⟩ := N.face_kept t ((π t).symm a)
    rw [faceOf_toTetComplex] at hx hx'
    rw [Equiv.apply_symm_apply] at hx'
    rw [hN, Equiv.apply_symm_apply] at hx
    exact ⟨x, hx, hx'⟩
  have hedge : ∀ t a b, a ≠ b → ∃ x, edgeOf H'.tri (old t) a b = N.edge (.inl x) ∧
      edgeOf H.tri t a b = Sum.elim id (fun _ => N.rim 0 2) x := by
    intro t a b hab
    obtain ⟨x, hx, hx'⟩ := N.edge_kept t ((π t).symm a) ((π t).symm b)
      ((π t).symm.injective.ne hab)
    change edgeOf H'.tri (old t) (π' (old t) _) (π' (old t) _) = _ at hx
    change edgeOf H.tri t (π t _) (π t _) = _ at hx'
    rw [hN] at hx
    simp only [Equiv.apply_symm_apply] at hx hx'
    exact ⟨x, hx, hx'⟩
  -- the sides to which the new tetrahedra are glued from outside
  let far : Fin 2 → Fin 2 → H'.tri.Tet × Fin 4 := fun j i =>
    H'.tri.neighbourSide (pillow j) (label j (cavityApex i))
  have hfarFace : ∀ j i, faceAt H'.tri (far j i) = N.face (.inl
      (if j = 0 then .inl (N.outer (![1, 0] i)) else .inr (![1, 0] i))) := by
    intro j i
    refine (faceAt_neighbourSide (pillow j, label j (cavityApex i))).trans ((hnewFace j _).trans ?_)
    fin_cases i <;> rfl
  have hcut : ∀ j i, ∃ t, old t = (far j i).1 := by
    intro j i
    obtain ⟨t | j', hx⟩ := N.tet.surjective (far j i).1
    · exact ⟨t, hx⟩
    exfalso
    obtain ⟨v, hv⟩ := (label j').surjective (far j i).2
    have hne : j' ≠ j := by
      rintro rfl
      exact otherSide_fst_ne hT' (pillow j', label j' (cavityApex i)) hx.symm
    have h := (hfarFace j i).symm.trans ((congrArg (faceAt H'.tri)
      (Prod.ext hx hv : (pillow j', label j' v) = far j i)).symm.trans (hnewFace j' v))
    have h := N.face.injective h
    fin_cases j <;> fin_cases j' <;> fin_cases v <;>
      simp [TetComplex.luneFace, ν, Equiv.swap_apply_def] at h hne
  choose cut hcut using hcut
  let cutSide : Fin 2 → Fin 2 → H.tri.Tet × Fin 4 := fun j i => (cut j i, (far j i).2)
  have hcutSide : ∀ j i, (old (cutSide j i).1, (cutSide j i).2) = far j i :=
    fun j i => Prod.ext (hcut j i) rfl
  have hback : ∀ j i, H'.tri.neighbourSide (old (cutSide j i).1) (cutSide j i).2 =
      (pillow j, label j (cavityApex i)) := fun j i => by
    rw [show old (cutSide j i).1 = (far j i).1 from hcut j i]
    exact neighbourSide_neighbourSide _ _ _
  have hcutFace : ∀ j i, faceAt H.tri (cutSide j i) = N.outer (![1, 0] i) := fun j i => by
    obtain ⟨x, hx, hx'⟩ := hface (cutSide j i).1 (cutSide j i).2
    rw [hcutSide, hfarFace] at hx
    have h := Sum.inl_injective (N.face.injective hx)
    rw [show faceAt H.tri (cutSide j i) = _ from hx', ← h]
    split_ifs <;> rfl
  have houter : N.outer 1 ≠ N.outer 0 := by
    intro h
    have h23 : faceAt H'.tri (pillow 0, label 0 3) = faceAt H'.tri (pillow 0, label 0 2) := by
      rw [hnewFace, hnewFace]
      simp [TetComplex.luneFace, ν, Equiv.swap_apply_def, h]
    rcases eq_or_eq_neighbourSide_of_faceAt_eq h23 with h' | h'
    · exact absurd ((label 0).injective (congrArg Prod.snd h')) (by decide)
    · exact otherSide_fst_ne hT' (pillow 0, label 0 2) (congrArg Prod.fst h').symm
  have hopp : ∀ i, H.tri.neighbourSide (cutSide 0 i).1 (cutSide 0 i).2 = cutSide 1 i := fun i => by
    rcases eq_or_eq_neighbourSide_of_faceAt_eq ((hcutFace 1 i).trans (hcutFace 0 i).symm)
      with h | h
    · have h' : far 1 i = far 0 i := by rw [← hcutSide, ← hcutSide, h]
      have h'' := (hfarFace 1 i).symm.trans ((congrArg _ h').trans (hfarFace 0 i))
      simp at h''
    · exact h.symm
  -- the named corners and the common edge
  let cutMap : Fin 2 → Fin 2 → Perm (Fin 4) := fun j i =>
    H'.tri.gluingPerm (pillow j) (label j (cavityApex i)) * label j
  have hapex : ∀ j i, cutMap j i (cavityApex i) = (cutSide j i).2 :=
    fun j i => gluingPerm_apply_self _ _ _
  have hcutPoint : ∀ j i v, v ≠ cavityApex i →
      cornerPoint hT' (old (cut j i)) (cutMap j i v) = (N.point (ν v)).1 := fun j i v hv => by
    rw [hcut]
    exact (cornerPoint_neighbourSide hT' ((label j).injective.ne hv)).trans
      (congrArg Subtype.val (hpoint j v))
  have hends : ∀ i, (0 : Fin 4) ≠ cavityApex i ∧ (1 : Fin 4) ≠ cavityApex i := by decide
  have hcutEdge : ∀ j i, edgeOf H'.tri (old (cut j i)) (cutMap j i 0) (cutMap j i 1) =
      N.edge (.inl (if j = 0 then .inl (N.rim 0 2) else .inr ())) := fun j i => by
    rw [hcut]
    refine (edgeOf_neighbourSide ((label j).injective.ne (by decide))
      ((label j).injective.ne (hends i).1) ((label j).injective.ne (hends i).2)).trans
      ((hnewEdge j 0 1 (by decide)).trans ?_)
    fin_cases j <;> rfl
  have holdEdge : ∀ j i, edgeOf H.tri (cut j i) (cutMap j i 0) (cutMap j i 1) = N.rim 0 2 :=
    fun j i => by
      obtain ⟨x, hx, hx'⟩ := hedge (cut j i) _ _ ((cutMap j i).injective.ne zero_ne_one)
      rw [hcutEdge] at hx
      rw [hx', ← Sum.inl_injective (N.edge.injective hx)]
      split_ifs <;> rfl
  -- the other sides
  have hkeep : ∀ t a, (∀ i, (t, a) ≠ cutSide 0 i ∧
      (t, a) ≠ H.tri.neighbourSide (cutSide 0 i).1 (cutSide 0 i).2) →
      H'.tri.neighbourSide (old t) a =
        (old (H.tri.neighbourSide t a).1, (H.tri.neighbourSide t a).2) := by
    intro t a hta
    obtain ⟨x, hx, hx'⟩ := hface t a
    obtain ⟨y, hy, hy'⟩ := hface (H.tri.neighbourSide t a).1 (H.tri.neighbourSide t a).2
    have hg : ∀ i, faceAt H.tri (t, a) ≠ N.outer i := fun i h => by
      have h' : N.outer i = faceAt H.tri (cutSide 0 (![1, 0] i)) := by
        rw [hcutFace]
        fin_cases i <;> rfl
      rcases eq_or_eq_neighbourSide_of_faceAt_eq (h.trans h') with h | h
      exacts [(hta _).1 h, (hta _).2 h]
    have key : ∀ x, Sum.elim id N.outer x = faceAt H.tri (t, a) →
        x = .inl (faceAt H.tri (t, a)) := by
      rintro (f | i) h
      exacts [congrArg Sum.inl h, absurd h.symm (hg i)]
    rw [key x hx'.symm] at hx
    rw [key y (hy'.symm.trans (faceAt_neighbourSide (t, a)))] at hy
    rcases eq_or_eq_neighbourSide_of_faceAt_eq (hy.trans hx.symm) with h | h
    · have h2 : (H.tri.neighbourSide t a).2 = a := congrArg Prod.snd h
      exact absurd (Prod.ext (Sum.inl_injective (N.tet.injective (congrArg Prod.fst h))) h2)
        (neighbourSide_ne H.tri t a)
    · exact h.symm
  have hlead : ∀ j, H'.tri.edge (pillow j) (leadingEdge (label j)) =
      N.edge (TetComplex.luneEdge N.rim j 0 2) := fun j =>
    (edgeOf_eq ((label j).injective.ne zero_ne_one)).symm.trans (hnewEdge j 0 1 (by decide))
  have hinner : ∀ v : Fin 4, v = 0 ∨ v = 1 →
      H'.tri.neighbourSide (pillow 0) (label 0 v) = (pillow 1, label 1 v) := fun v hv => by
    have h : faceAt H'.tri (pillow 1, label 1 v) = faceAt H'.tri (pillow 0, label 0 v) := by
      rw [hnewFace, hnewFace]
      rcases hv with rfl | rfl <;> rfl
    rcases eq_or_eq_neighbourSide_of_faceAt_eq h with h | h
    · simpa using N.tet.injective (congrArg Prod.fst h)
    · exact h.symm
  let keep : H.tri.Tet ≃ {t : H'.tri.Tet // t ∉ Set.range pillow} := Equiv.ofBijective
    (fun t => ⟨old t, fun ⟨j, hj⟩ => by simpa using N.tet.injective hj⟩)
    ⟨fun t u h => Sum.inl_injective (N.tet.injective (congrArg Subtype.val h)), fun ⟨t, ht⟩ => by
      obtain ⟨t | j, rfl⟩ := N.tet.surjective t
      exacts [⟨t, rfl⟩, absurd ⟨j, rfl⟩ ht]⟩
  let m : ZeroTwoMove H.tri H'.tri :=
    { pillow := pillow
      pillow_injective := N.tet.injective.comp Sum.inr_injective
      keep := keep
      label := label
      outerSide := cutSide 0
      outerMap := cutMap 0
      outerMap_apex := hapex 0
      faces_ne := by
        refine ⟨fun h => houter ?_, fun h => houter ?_⟩
        · exact (hcutFace 0 0).symm.trans ((congrArg _ h).symm.trans (hcutFace 0 1))
        · exact (hcutFace 0 0).symm.trans ((faceAt_neighbourSide _).symm.trans
            ((congrArg _ h).symm.trans (hcutFace 0 1)))
      common_ends := vertexAt_eq_of_edgeOf_eq hT ((holdEdge 0 0).trans (holdEdge 0 1).symm)
        (hcorner'.2 ((hcutPoint 0 0 0 (hends 0).1).trans (hcutPoint 0 1 0 (hends 1).1).symm))
      split := by
        rw [hlead, hlead]
        exact fun h => by simpa [TetComplex.luneEdge] using N.edge.injective h
      glue_inner := fun v hv => ⟨hinner v hv, gluingPerm_eq_of_cornerPoint hT' (hinner v hv) _
        (by simp) fun u _ => by
          obtain ⟨w, rfl⟩ := (label 0).surjective u
          rw [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
          exact congrArg Subtype.val ((hpoint 1 w).trans (hpoint 0 w).symm)⟩
      glue_first := fun i => ⟨hback 0 i, by
        change H'.tri.gluingPerm (old (cut 0 i)) (far 0 i).2 = _
        rw [hcut, mul_inv_rev, mul_inv_cancel_left]
        exact gluingPerm_neighbourSide _ _ _⟩
      glue_second := fun i => by
        rw [hopp i]
        refine ⟨hback 1 i, gluingPerm_eq_of_cornerPoint hT' (hback 1 i) _ ?_ fun v hv => ?_⟩
        · have h : H.tri.gluingPerm (cutSide 0 i).1 (cutSide 0 i).2 (cutMap 0 i (cavityApex i)) =
              (cutSide 1 i).2 := by rw [hapex, gluingPerm_apply_self, hopp]
          rw [← h]
          simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
        · obtain ⟨w, rfl⟩ := (H.tri.gluingPerm (cutSide 0 i).1 (cutSide 0 i).2).surjective v
          obtain ⟨u, rfl⟩ := (cutMap 0 i).surjective w
          have hu : cutMap 0 i u ≠ (cutSide 0 i).2 := fun h => hv (by
            rw [h, gluingPerm_apply_self, hopp])
          simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
          refine (congrArg Subtype.val (hpoint 1 u)).trans
            ((hcutPoint 0 i u fun h => hu ?_).symm.trans (hcorner'.1 ?_))
          · rw [h, hapex]
          · rw [← hopp i]
            exact (cornerPoint_neighbourSide hT hu).symm
      glue_keep := fun t a hta => ⟨hkeep t a hta, gluingPerm_eq_of_cornerPoint hT' (hkeep t a hta) _
        (gluingPerm_apply_self _ _ _) fun v hv =>
          hcorner'.1 (cornerPoint_neighbourSide hT hv)⟩
      ideal_keep := fun t a => iff_of_false (hT'.1 _ _) (hT.1 _ _) }
  -- the link
  have hrep : ∀ x, ∃ t a b, a ≠ b ∧ edgeOf H'.tri (old t) a b = N.edge (.inl x) ∧
      edgeOf H.tri t a b = Sum.elim id (fun _ => N.rim 0 2) x := by
    have hcut' := fun j => (cutMap j 0).injective.ne (zero_ne_one (α := Fin 4))
    rintro (e | ⟨⟩)
    · rcases eq_or_ne e (N.rim 0 2) with rfl | he
      · exact ⟨cut 0 0, _, _, hcut' 0, hcutEdge 0 0, holdEdge 0 0⟩
      · obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
        obtain ⟨x | ⟨⟩, hx, hx'⟩ := hedge t a b hab
        · exact ⟨t, a, b, hab, hx.trans (congrArg (fun e => N.edge (.inl (.inl e))) hx'.symm), rfl⟩
        · exact absurd hx' he
    · exact ⟨cut 1 0, _, _, hcut' 1, hcutEdge 1 0, holdEdge 1 0⟩
  refine ⟨{ m with
    crushes := hcrush
    link_iff := fun t s => ⟨fun h => ?_, fun ⟨t', s', hs, hl⟩ => ?_⟩
    new_notMem := fun h => ?_ }, fun t => rfl⟩
  · obtain ⟨x, hx, hl⟩ : ∃ x, Sum.elim id (fun _ => N.rim 0 2) x = H.tri.edge t s ∧
        N.edge (.inl x) ∈ H'.linkEdges := by
      rcases eq_or_ne (H.tri.edge t s) (N.rim 0 2) with he | he
      · rcases N.link_merge.1 (he ▸ h) with h' | h'
        exacts [⟨.inl (N.rim 0 2), he.symm, h'⟩, ⟨.inr (), he.symm, h'⟩]
      · exact ⟨.inl (H.tri.edge t s), rfl, (N.link_kept _ he).1 h⟩
    obtain ⟨t', a, b, hab, h1, h2⟩ := hrep x
    exact ⟨t', ⟨{a, b}, Finset.card_pair hab⟩, (edgeOf_eq hab).symm.trans (h2.trans hx),
      (edgeOf_eq hab).symm.trans h1 ▸ hl⟩
  · obtain ⟨a, b, hab, hs'⟩ := Finset.card_eq_two.1 s'.2
    obtain rfl : s' = ⟨{a, b}, Finset.card_pair hab⟩ := Subtype.ext hs'
    obtain ⟨x, hx, hx'⟩ := hedge t' a b hab
    rw [edgeOf_eq hab] at hx hx'
    rw [← hs, hx']
    replace hl : N.edge (.inl x) ∈ H'.linkEdges := hx ▸ hl
    rcases x with e | ⟨⟩
    · rcases eq_or_ne e (N.rim 0 2) with rfl | he
      exacts [N.link_merge.2 (Or.inl hl), (N.link_kept e he).2 hl]
    · exact N.link_merge.2 (Or.inr hl)
  · refine N.axis_notMem ?_
    have h' := hnewEdge 0 2 3 (by decide)
    rw [edgeOf_eq ((label 0).injective.ne (by decide))] at h'
    exact h' ▸ h

variable (o H H') in
/-- **Agreement.** There is an official lune H-move from `H` to `H'` exactly when their complexes,
for positive numberings that agree on the kept tetrahedra, differ by a lune move and `H'` crushes to
`H` along these tetrahedra. -/
theorem nonempty_luneHMove_iff : Nonempty (LuneHMove H H') ↔
    ∃ (π : H.tri.Tet → Perm (Fin 4)) (π' : H'.tri.Tet → Perm (Fin 4))
      (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π')
      (N : (toTetComplex H' hπ').Lune (toTetComplex H hπ)),
      (∀ t, π' (N.tet (.inl t)) = π t) ∧ CrushesTo H'.tri H.tri fun t => N.tet (.inl t) := by
  refine ⟨fun ⟨m⟩ => ?_, fun ⟨π, π', hπ, hπ', N, hN, hcrush⟩ =>
    ⟨(exists_luneHMove hπ hπ' N hN hcrush).choose⟩⟩
  obtain ⟨π, hπ⟩ := exists_isPositiveNumbering (o := o) H.quasiRegular
  obtain ⟨π', hπ', hkeep⟩ := exists_isPositiveNumbering_of_crushesTo m.crushes
    (Subtype.val_injective.comp m.keep.injective) H.quasiRegular H'.quasiRegular hπ
  obtain ⟨N, hN, -⟩ := m.exists_lune hπ hπ' hkeep
  exact ⟨π, π', hπ, hπ', N, fun t => by rw [hN, hkeep], by simpa only [hN] using m.crushes⟩

end Published3.Links.LuneMove
