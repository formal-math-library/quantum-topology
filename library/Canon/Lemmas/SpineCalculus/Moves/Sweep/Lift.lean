/-
Lifting the tetrahedra of a sweep to the cone over the star.
-/
import Canon.Lemmas.SpineCalculus.Moves.ConeRigidity
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Next

/-!
# Lifting a sweep to the cone over the star

In a sweep of `v` by `w` the tetrahedra over the star of `v` in the first triangulation fill the
star. Their maps lift continuously to the cone of paths towards `v`, with the first coordinates
where the weights at `v` and `w` vanish. This holds at the start and is kept by each step. It says
on which side of each face opposite `v` the tetrahedra lie, which their sets of points alone do
not.

## Main definitions

* `SpineCalculus.SweepState.start`: the triangulation itself as a state at the empty set.
* `SpineCalculus.SweepState.HasLift`: the maps lift to the cone.

## Main results

* `SpineCalculus.SweepState.hasLift_start`, `SpineCalculus.SweepState.hasLift_next`.
* `SpineCalculus.SweepState.mem_openStar`: what has weight at `v` or `w` is in the open star.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset Equiv
open SpineCalculus.Flip QuantumHyperbolic
open scoped unitInterval

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v w : M}
  {X : Finset T.Tet} {L : Set (SplitEdge T)} {Y : LinkedTriangulation M} {x : T.Tet} {c : Fin 4}

/-- Paths of the cone that end in one point of the open star are equal. -/
theorem ray_eq_of_mem_openStar {F G : C(I, M)} (hF : F ∈ Set.range (ray hT v))
    (hG : G ∈ Set.range (ray hT v)) (h : F 1 = G 1) (ho : F 1 ∈ openStar hT v) : F = G := by
  obtain ⟨⟨⟨⟨t, a⟩, ha⟩, y⟩, rfl⟩ := hF
  obtain ⟨⟨⟨⟨u, b⟩, hb⟩, z⟩, rfl⟩ := hG
  obtain ⟨t₀, a₀, x₀, ha₀, hx₀, he⟩ := ho
  simp only [ray_one] at h he
  obtain ⟨a', ha', hy, -⟩ := exists_tetMap_towardsVertex_eq hT ha₀ hx₀ he 1
  obtain rfl := cornerPoint_injective hT _ (ha'.trans ha.symm)
  refine ContinuousMap.ext fun s => ?_
  obtain ⟨b', hb', -, hs⟩ := exists_tetMap_towardsVertex_eq hT ha (hy ▸ hx₀) h s
  obtain rfl := cornerPoint_injective hT _ (hb'.trans hb.symm)
  exact hs.symm

/-- The tetrahedron behind a split one: itself, the one it was, or the first at its face. -/
def roleTet : SplitRole hT v X → T.Tet
  | .inl u => u.1
  | .inr (.inl u) => u.1
  | .inr (.inr f) => (T.side (f.1, false)).1

/-- A kept tetrahedron has the same one behind it. -/
theorem roleTet_keepRole (hc : cornerPoint hT x c = v) (hx : x ∉ X) {r : SplitRole hT v X}
    (h : ∀ a (ha : IsPresentName hT v x c X a), stepRole ha ≠ r) :
    roleTet (keepRole hc hx r h) = roleTet r := by
  rcases r with u | u | f <;> rfl

/-- The vertex at `v` behind a tetrahedron of a step. -/
theorem exists_cornerAt_stepRole (hc : cornerPoint hT x c = v) {Z : Finset T.Tet} {a : Fin 5}
    (h : IsPresentName hT v x c Z a) :
    ∃ c' : CornerAt hT v, c'.1.1 = roleTet (stepRole h) := by
  rcases h.cases with ⟨rfl, h'⟩ | ⟨h4, rfl, h'⟩ | ⟨i, h4, hac, rfl, hi, h'⟩
  · exact ⟨⟨(x, c), hc⟩, by simp [stepRole, roleTet]⟩
  · exact ⟨⟨(x, c), hc⟩, by simp [stepRole, roleTet, h4]⟩
  · refine ⟨⟨(_, coneIndex hT v h'.1), (coneIndex_spec h'.1).2⟩, ?_⟩
    have hch : ∀ j : Fin 4, i.castSucc = j.castSucc → j = i := fun j hj =>
      (Fin.castSucc_injective _ hj).symm
    rw [stepRole, dif_neg h4, dif_neg hac]
    simp only [roleTet, hch _ ((h.cases.resolve_left fun e => h4 e.1).resolve_left
      fun e => hac e.2.1).choose_spec.2.2.1]

/-- Where the weights at `v` and at `4` vanish all tetrahedra of a step have the coordinates of
`x` in the cone. -/
theorem ray_piece (hc : cornerPoint hT x c = v) {Z : Finset T.Tet} {P : Finset (Fin 5)} {a : Fin 5}
    (h : IsPresentName hT v x c Z a) (u : FlipPoint P) (ha : u.1 a = 0) (h4 : u.1 4 = 0)
    (hu : u.1 c.castSucc = 0) (c' : CornerAt hT v) (hc' : c'.1.1 = roleTet (stepRole h)) :
    ray hT v ⟨c', renamePoint (fivePerm T x c a) (piece a 1 u ha)⟩ =
      ray hT v ⟨⟨(x, c), hc⟩, piece 4 1 u h4⟩ := by
  have hy : ∀ j : Fin 4, (piece 4 1 u h4).1 j = u.1 j.castSucc := fun j => by
    show u.1 (Fin.succAbove 4 j) = _
    rw [show (4 : Fin 5) = Fin.last 4 from rfl, Fin.succAbove_last]
  have key : ∀ π : Perm (Fin 4), (∀ b, (piece 4 1 u h4).1 (π.symm (fiveIndex T x c a
      (a.succAbove b))) = u.1 (a.succAbove b)) →
        renamePoint (fivePerm T x c a) (piece a 1 u ha) = renamePoint π (piece 4 1 u h4) := by
    refine fun π hπ => Subtype.ext (funext fun d => ?_)
    obtain ⟨b, rfl⟩ := (fivePerm T x c a).surjective d
    show u.1 (a.succAbove ((fivePerm T x c a).symm (fivePerm T x c a b))) = _
    rw [Equiv.symm_apply_apply]
    exact (hπ b).symm
  obtain ⟨⟨t', d⟩, hd⟩ := c'
  rcases h.cases with ⟨rfl, h'⟩ | ⟨h4', rfl, h'⟩ | ⟨i, h4', hac, rfl, hi, h'⟩
  · simp [stepRole, roleTet] at hc'
    subst hc'
    obtain rfl := cornerPoint_injective hT _ (hd.trans hc.symm)
    rw [key 1, renamePoint_one]
    intro b
    have hb := Fin.succAbove_ne (4 : Fin 5) b
    generalize (4 : Fin 5).succAbove b = n at hb ⊢
    obtain ⟨j, rfl⟩ := exists_castSucc hb
    simp [fiveIndex, castSucc_ne_four, hy, show (1 : Perm (Fin 4)).symm = 1 from rfl]
  · simp [stepRole, roleTet, h4'] at hc'
    subst hc'
    obtain rfl := cornerPoint_injective hT _ (hd.trans hc.symm)
    rw [key 1, renamePoint_one]
    intro b
    have hb := Fin.succAbove_ne d.castSucc b
    generalize d.castSucc.succAbove b = n at hb ⊢
    by_cases hn : n = 4
    · subst hn
      simp [fiveIndex, castSucc_ne_four, hy, hu, h4, show (1 : Perm (Fin 4)).symm = 1 from rfl]
    · obtain ⟨j, rfl⟩ := exists_castSucc hn
      simp [fiveIndex, castSucc_ne_four, hy, show (1 : Perm (Fin 4)).symm = 1 from rfl]
  · have hch : ∀ j : Fin 4, i.castSucc = j.castSucc → j = i := fun j hj =>
      (Fin.castSucc_injective _ hj).symm
    rw [stepRole, dif_neg h4', dif_neg hac] at hc'
    simp only [roleTet, hch _ ((h.cases.resolve_left fun e => h4' e.1).resolve_left
      fun e => hac e.2.1).choose_spec.2.2.1] at hc'
    subst hc'
    obtain rfl : d = toFirst T x i c :=
      cornerPoint_injective hT _ (hd.trans ((cornerPoint_toFirst hT hi.symm).trans hc).symm)
    rw [key (toFirst T x i)]
    · refine ContinuousMap.ext fun s => ?_
      show tetMap hT _ (towardsVertex _ s (renamePoint (toFirst T x i) _)) =
        tetMap hT x (towardsVertex c s _)
      rw [← renamePoint_towardsVertex]
      have hz : (towardsVertex c s (piece 4 1 u h4)).1 i = 0 := by
        rw [towardsVertex_apply_of_ne hi, hy, ha, mul_zero]
      generalize towardsVertex c s (piece 4 1 u h4) = z at hz ⊢
      have hside := side_sideFace T x i
      cases hb : (T.side.symm (x, i)).2 <;> rw [hb] at hside
      · simp [toFirst, hb, hside]
      · have hz' : (renamePoint (T.perm (sideFace T x i)).symm z).1
            (T.side (sideFace T x i, false)).2 = 0 := by
          show z.1 ((T.perm (sideFace T x i)).symm.symm _) = 0
          rw [Equiv.symm_symm, T.perm_apex, hside]
          exact hz
        have := tetMap_perm hT (sideFace T x i) (y := z) hz' (funext fun e => by
          show z.1 e = z.1 ((T.perm (sideFace T x i)).symm.symm ((T.perm (sideFace T x i)).symm e))
          simp)
        rw [hside] at this
        show tetMap hT (T.side (sideFace T x i, false)).1 (renamePoint (toFirst T x i) z) = _
        rw [show toFirst T x i = (T.perm (sideFace T x i)).symm by simp [toFirst, hb]]
        exact this.symm
    · intro b
      have hb := Fin.succAbove_ne i.castSucc b
      generalize i.castSucc.succAbove b = n at hb ⊢
      by_cases hn : n = 4
      · subst hn
        simp [fiveIndex, castSucc_ne_four, hy, hi, ha, h4]
      · obtain ⟨j, rfl⟩ := exists_castSucc hn
        simp [fiveIndex, castSucc_ne_four, hy, hi]

namespace SweepState

/-- The names of the link edges of a triangulation. -/
def linkNames (X₀ : LinkedTriangulation M) : Set (SplitEdge X₀.tri) :=
  (fun e => Sum.inl (e, false)) '' X₀.linkEdges

variable (v w) in
/-- The triangulation itself is the state at the empty set. -/
def start (X₀ : LinkedTriangulation M) :
    SweepState X₀.quasiRegular v w ∅ (linkNames X₀) X₀ where
  role :=
    { toFun := fun t => .inl ⟨t, notMem_empty t⟩
      invFun := roleTet
      left_inv := fun _ => rfl
      right_inv := fun r => by
        rcases r with u | u | f
        · rfl
        · exact absurd u.2 (notMem_empty _)
        · exact absurd f.2.2 (by simp) }
  num _ := 1
  corner_eq _ _ := rfl
  cell_eq t a := by
    obtain ⟨g, b, hg⟩ := X₀.tri.exists_side_eq (t, a)
    obtain ⟨hg1, hg2⟩ := Prod.ext_iff.1 hg
    dsimp only at hg1 hg2
    subst hg1 hg2
    cases b <;> simp [neighbourSide_side_false, neighbourSide_side_true] <;>
      exact congrArg (fun g => Sum.inl (g, false)) (by simp)
  map_old t u h z := by
    cases Sum.inl.inj h
    rfl
  map_base t u h := nomatch h
  link_iff t a b _ := (Function.Injective.mem_set_image fun e e' h =>
    congrArg Prod.fst (Sum.inl_injective h)).symm

variable (S : SweepState hT v w X L Y)

/-- The maps over the star lift to the cone, with the first coordinates where the weights at `v`
and `w` vanish. -/
def HasLift : Prop :=
  ∀ (t : Y.tri.Tet) (d : CornerAt hT v), d.1.1 = roleTet (S.role t) →
    ∃ g : C(stdSimplex ℝ (Fin 4), C(I, M)), ∀ z,
      g z ∈ Set.range (ray hT v) ∧ g z 1 = tetMap Y.quasiRegular t z ∧
        ((∀ a, cornerPoint Y.quasiRegular t a = v ∨ cornerPoint Y.quasiRegular t a = w →
            z.1 a = 0) → g z = ray hT v ⟨d, renamePoint (S.num t) z⟩)

variable (v w) in
/-- At the start the coordinates themselves give the lift. -/
theorem hasLift_start (X₀ : LinkedTriangulation M) : (start v w X₀).HasLift := by
  intro t d hd
  change d.1.1 = t at hd
  subst hd
  refine ⟨⟨fun z => ray X₀.quasiRegular v ⟨d, z⟩,
    (continuous_ray X₀.quasiRegular v).comp continuous_sigmaMk⟩, fun z => ⟨⟨_, rfl⟩,
      ray_one _ _ _, fun _ => rfl⟩⟩

variable {S}

/-- A point with weight at `v` or `w` in a state is in the open star of `v`. -/
theorem mem_openStar (S : SweepState hT v w X L Y) (hX : ∀ u ∈ X, ∃ a, cornerPoint hT u a = v)
    (hw : ∀ u a, cornerPoint hT u a ≠ w) {t : Y.tri.Tet} {z : stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (ha : cornerPoint Y.quasiRegular t a = v ∨ cornerPoint Y.quasiRegular t a = w)
    (hz : 0 < z.1 a) : tetMap Y.quasiRegular t z ∈ openStar hT v := by
  obtain ⟨u, y, hy⟩ := exists_tetMap_eq hT (tetMap Y.quasiRegular t z)
  by_contra hno
  have hy0 : ∀ b, cornerPoint hT u b = v → y.1 b = 0 := fun b hb => by
    by_contra h0
    exact hno ⟨u, b, y, hb, (y.2.1 b).lt_of_ne (Ne.symm h0), hy⟩
  -- A copy of `y` in the state.
  suffices h : ∃ t', ∃ π : Perm (Fin 4), tetMap Y.quasiRegular t' (renamePoint π⁻¹ y) =
      tetMap Y.quasiRegular t z ∧ ∀ b, 0 < y.1 (π b) →
        cornerPoint Y.quasiRegular t' b ≠ v ∧ cornerPoint Y.quasiRegular t' b ≠ w by
    obtain ⟨t', π, he, hne⟩ := h
    obtain ⟨b, hb, hb', -⟩ := exists_tetMap_towardsVertex_eq Y.quasiRegular rfl hz he.symm 1
    have hpos : 0 < y.1 (π b) := by
      have : (renamePoint π⁻¹ y).1 b = y.1 (π b) := rfl
      rw [← this, hb']
      exact hz
    rcases ha with ha | ha
    exacts [(hne b hpos).1 (hb.trans ha), (hne b hpos).2 (hb.trans ha)]
  by_cases hu : u ∈ X
  · obtain ⟨t', ht'⟩ := S.role.surjective (.inr (.inl ⟨u, hu⟩))
    obtain ⟨d, hd⟩ := hX u hu
    refine ⟨t', S.num t', ?_, fun b hb => ?_⟩
    · refine ((S.map_base t' _ ht' ((S.num t').symm d) (by simpa using hd) _ ?_).trans ?_).trans hy
      · show y.1 (S.num t' ((S.num t').symm d)) = 0
        simpa using hy0 d hd
      · rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
        rfl
    · have hne : cornerPoint hT u (S.num t' b) ≠ v := fun h => hb.ne' (hy0 _ h)
      rw [S.corner_eq, ht', roleCorner, if_neg hne]
      exact ⟨hne, hw _ _⟩
  · obtain ⟨t', ht'⟩ := S.role.surjective (.inl ⟨u, hu⟩)
    refine ⟨t', S.num t', ?_, fun b hb => ?_⟩
    · refine ((S.map_old t' _ ht' _).trans ?_).trans hy
      rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
      rfl
    · rw [S.corner_eq, ht']
      exact ⟨fun h => hb.ne' (hy0 _ h), hw _ _⟩

variable (S : SweepState hT v w X L Y) (hc : cornerPoint hT x c = v) (hx : x ∉ X)
  (hdeg : ∀ e : T.Edge,
    (@Finset.filter _ (IsEdgeOfCut hT v X e) (Classical.decPred _) univ).card ≤ 2)
  (hw : ∀ u a, cornerPoint hT u a ≠ w) (hL : IsLinkFreeStep T X L x c) [T2Space M]
  (hcentre : stepNames T X x c = {4} → point T hT.1 x stdSimplex.barycenter = w)

open Classical in
/-- A step keeps the lift. -/
theorem hasLift_next (hS : S.HasLift) (hX : ∀ u ∈ X, ∃ a, cornerPoint hT u a = v) :
    (S.next hc hx hdeg (hw x) hL hcentre).HasLift := by
  intro y d hd
  rcases y with t | q
  · change d.1.1 = roleTet (S.newRole hc hx hdeg (.inl t)) at hd
    simp only [newRole, roleTet_keepRole] at hd
    obtain ⟨g, hg⟩ := hS t.1 d hd
    exact ⟨g, hg⟩
  change d.1.1 = roleTet (S.newRole hc hx hdeg (.inr q)) at hd
  simp only [newRole] at hd
  have hpres : ∀ p : ↥(stepNames T X x c), IsPresentName hT v x c X p.1 := fun p =>
    (stepNames_spec (hT := hT) hc hx p.1).1 p.2
  have hrole : ∀ p : ↥(stepNames T X x c),
      S.role (S.stepTet hc hx p) = stepRole (hpres p) := fun p =>
    S.role.apply_symm_apply _
  choose d' hd' using fun p => exists_cornerAt_stepRole hc (hpres p)
  choose g hg using fun p =>
    hS (S.stepTet hc hx p) (d' p) ((hd' p).trans (congrArg _ (hrole p)).symm)
  -- Points with no weight at the names of `v` and `w` have the coordinates of `x`.
  have hbase : ∀ (p : ↥(stepNames T X x c)) (u : FlipPoint (stepNames T X x c))
      (hp : u.1 p.1 = 0) (h4 : u.1 4 = 0),
      u.1 c.castSucc = 0 → g p (piece p.1 (S.stepOrder hc hx p) u hp) =
        ray hT v ⟨⟨(x, c), hc⟩, piece 4 1 u h4⟩ := by
    intro p u hp h4 hu
    rw [← ray_piece hc (hpres p) u hp h4 hu (d' p) (hd' p), (hg p _).2.2]
    · refine congrArg (fun z => ray hT v ⟨d' p, z⟩) (Subtype.ext (funext fun e => ?_))
      show u.1 (name p.1 (S.stepOrder hc hx p) ((S.num (S.stepTet hc hx p)).symm e)) =
        u.1 (name p.1 1 ((fivePerm T x c p.1).symm e))
      simp [stepOrder, name]
    · intro a ha
      show u.1 (name p.1 (S.stepOrder hc hx p) a) = 0
      rw [S.cornerPoint_stepTet] at ha
      generalize name p.1 (S.stepOrder hc hx p) a = n at ha ⊢
      by_cases hn : n = 4
      · rw [hn]
        exact h4
      obtain ⟨j, rfl⟩ := exists_castSucc hn
      simp only [fivePoint, dif_neg hn, Fin.castLT_castSucc] at ha
      rcases ha with ha | ha
      · rw [cornerPoint_injective hT x (ha.trans hc.symm)]
        exact hu
      · exact absurd ha (hw _ _)
  -- A point with one of these weights is in the open star.
  have hopen : ∀ (p : ↥(stepNames T X x c)) (u : FlipPoint (stepNames T X x c))
      (hp : u.1 p.1 = 0) (n : Fin 5),
      fivePoint hT w x n = v ∨ fivePoint hT w x n = w → u.1 n ≠ 0 →
        tetMap Y.quasiRegular (S.stepTet hc hx p) (piece p.1 (S.stepOrder hc hx p) u hp) ∈
          openStar hT v := by
    intro p u hp n hn hu
    have hnp : n ≠ p.1 := fun h => hu (h ▸ hp)
    refine S.mem_openStar hX hw (a := place p.1 (S.stepOrder hc hx p) n) ?_
      ((lt_of_le_of_ne ((piece p.1 (S.stepOrder hc hx p) u hp).2.1 _) (Ne.symm ?_)))
    · rw [S.cornerPoint_stepTet, name_place _ hnp]
      exact hn
    · show u.1 (name p.1 _ _) ≠ 0
      rwa [name_place _ hnp]
  have hagree : Agree (S.stepPatch hc hx hdeg).order fun p z => g p z := by
    intro p p' hne z z' hz hz'
    have hw' := weight_corr (Subtype.coe_injective.ne hne) _ _ z z' hz hz'
    let u : FlipPoint (stepNames T X x c) := ⟨weight p.1 (S.stepOrder hc hx p) z,
      isFlipPoint_weight p.2 (S.stepOrder hc hx p) z⟩
    have hu : u.1 = weight p'.1 (S.stepOrder hc hx p') z' := hw'.symm
    have hp : u.1 p.1 = 0 := weight_self _ _ _
    have hp' : u.1 p'.1 = 0 := by rw [hu]; exact weight_self _ _ _
    have e : piece p.1 (S.stepOrder hc hx p) u hp = z := piece_weight _ z u rfl hp
    have e' : piece p'.1 (S.stepOrder hc hx p') u hp' = z' := piece_weight _ z' u hu hp'
    by_cases h : u.1 4 = 0 ∧ u.1 c.castSucc = 0
    · show g p z = g p' z'
      rw [← e, ← e', hbase p u hp h.1 h.2, hbase p' u hp' h.1 h.2]
    have hend : g p z 1 = g p' z' 1 := by
      rw [(hg p z).2.1, (hg p' z').2.1]
      exact (S.stepPatch hc hx hdeg).agree_point Y.quasiRegular.1 p p' hne z z' hz hz'
    refine ray_eq_of_mem_openStar (hg p z).1 (hg p' z').1 hend ?_
    rw [(hg p z).2.1, ← e]
    rw [not_and_or] at h
    rcases h with h | h
    · exact hopen p u hp 4 (.inr (by simp [fivePoint])) h
    · exact hopen p u hp c.castSucc (.inl (by simp [fivePoint, castSucc_ne_four, hc])) h
  let back := Patch.backWeights (P := stepNames T X x c) (stepOrd T X x c) ⟨4, four_mem_stepNames⟩ q
  refine ⟨⟨fun z => landing _ (fun p z => g p z) (back z),
    (continuous_landing hagree fun p => (g p).continuous).comp
      (((continuous_shift _).comp (continuous_weight (q : Fin 5) 1)).subtype_mk _)⟩, fun z => ?_⟩
  obtain ⟨p, hp, hp0⟩ := (back z).2.2
  have hland := landing_eq hagree (back z) ⟨p, hp⟩ hp0
  refine ⟨?_, ?_, fun hz => ?_⟩
  · show landing (S.stepPatch hc hx hdeg).order (fun p z => g p z) (back z) ∈ _
    rw [hland]
    exact (hg ⟨p, hp⟩ _).1
  · show landing (S.stepPatch hc hx hdeg).order (fun p z => g p z) (back z) 1 = _
    rw [hland, (hg ⟨p, hp⟩ _).2.1]
    exact (landing_eq ((S.stepPatch hc hx hdeg).agree_point Y.quasiRegular.1) (back z) ⟨p, hp⟩
      hp0).symm
  show landing (S.stepPatch hc hx hdeg).order (fun p z => g p z) (back z) = _
  set S' := S.next hc hx hdeg (hw x) hL hcentre
  have hq4 : (q : Fin 5) ≠ 4 := fun h => mem_compl.1 q.2 (h ▸ four_mem_stepNames)
  have hz' : ∀ n : Fin 5, fivePoint hT w x n = v ∨ fivePoint hT w x n = w →
      weight q.1 1 z n = 0 := by
    intro n hn
    by_cases hnq : n = q.1
    · rw [hnq, weight_self]
    obtain ⟨a, rfl⟩ : ∃ a, name q.1 1 a = n := ⟨_, name_place 1 hnq⟩
    rw [weight_name]
    refine hz a ?_
    rw [S'.corner_eq]
    show roleCorner w (S.newRole hc hx hdeg (.inr q)) (fiveIndex T x c q.1 (q.1.succAbove a)) = v ∨
      roleCorner w (S.newRole hc hx hdeg (.inr q)) (fiveIndex T x c q.1 (q.1.succAbove a)) = w
    simp only [newRole, roleCorner_stepRole hc _ (Fin.succAbove_ne _ _)]
    exact hn
  have h4 : weight q.1 1 z 4 = 0 := hz' 4 (.inr (by simp [fivePoint]))
  have hu : (back z).1 = weight q.1 1 z :=
    shift_eq_self _ (isFlipPoint_weight q.2 1 z).1.1 (q := 4)
      (by simpa using (four_mem_stepNames : (4 : Fin 5) ∈ stepNames T X x c)) h4
  rw [landing_eq hagree (back z) ⟨4, four_mem_stepNames⟩ (hu ▸ h4)]
  refine (hbase ⟨4, four_mem_stepNames⟩ (back z) _ (hu ▸ h4)
    (hu ▸ hz' c.castSucc (.inl (by simp [fivePoint, castSucc_ne_four, hc])))).trans ?_
  rw [← ray_piece hc ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2)) (back z)
    (hu ▸ weight_self _ _ _) _
    (hu ▸ hz' c.castSucc (.inl (by simp [fivePoint, castSucc_ne_four, hc])))
    d hd, piece_weight 1 z (back z) hu]
  rfl

end SweepState

end SpineCalculus
