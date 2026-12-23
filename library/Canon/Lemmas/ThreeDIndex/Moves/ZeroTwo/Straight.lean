/-
Multicurves that go straight through the pillow of a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Fitted
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.PillowType

/-!
# Going straight through the pillow

An arc that crosses a cut face is led through the two new tetrahedra around a corner away from the
common edge, so that the two new tetrahedra carry equal arcs at corners of equal names.  Fitting
lists with such lengths are determined by their restriction to the old tetrahedra, which fits; with
the weights of components this shows that the components correspond and that the new multicurve is
essential with the old one.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- Arcs on one component give the same turning numbers of their component. -/
theorem NormalMulticurve.componentTurning_eq_of_sameComponent (γ : T.NormalMulticurve)
    {x y : T.Tet × Fin 4 × Fin 4 × ℕ} (hxy : γ.SameComponent x y) :
    γ.componentTurning x = γ.componentTurning y := by
  funext t a c
  exact sum_congr rfl fun i _ =>
    if_congr ⟨fun h => hxy.symm.trans _ _ _ h, fun h => hxy.trans _ _ _ h⟩ rfl rfl

namespace ZeroTwoMove

variable {M' : Type*} [TopologicalSpace M'] {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')
  {α β : Type*}

/-- The crossings of the cut face `i` at its named vertex `v`, from the named corner `c` to `d`. -/
def faceCrossings (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) (i : Fin 2)
    (v c d : Fin 4) : List α :=
  fromCorner flip L (m.cutSide 0 i).1 (m.cutMap 0 i v) (m.cutMap 0 i c) (m.cutMap 0 i d)

/-- The lists at the named corners of the pillow. -/
def straightList (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) (v w : Fin 4) : List α :=
  ![![[], [], m.faceCrossings flip L 0 0 2 1, m.faceCrossings flip L 1 0 3 1],
    ![[], [], m.faceCrossings flip L 0 1 2 0, m.faceCrossings flip L 1 1 3 0],
    ![m.faceCrossings flip L 0 2 0 1, [], [], []],
    ![m.faceCrossings flip L 1 3 0 1, [], [], []]] v w

open Classical in
/-- The lists after the move: the old ones, and straight ones in the pillow. -/
def straight (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) (t' : T'.Tet) (a c : Fin 4) :
    List α :=
  if h : ∃ p, m.pillow p = t' then
    m.straightList flip L ((m.label h.choose).symm a) ((m.label h.choose).symm c)
  else L (m.keep.symm ⟨t', fun ⟨p, hp⟩ => h ⟨p, hp⟩⟩) a c

/-- The old lists are kept. -/
theorem straight_keep (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) (t : T.Tet)
    (a c : Fin 4) : m.straight flip L (m.keep t).1 a c = L t a c := by
  unfold straight
  rw [dif_neg]
  · congr 1
    exact m.keep.symm_apply_apply t
  · rintro ⟨p, hp⟩
    exact (m.keep t).2 ⟨p, hp⟩

/-- The new lists have the named values. -/
theorem straight_pillow (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) (p : Fin 2)
    (v w : Fin 4) :
    m.straight flip L (m.pillow p) (m.label p v) (m.label p w) = m.straightList flip L v w := by
  have hex : ∃ q, m.pillow q = m.pillow p := ⟨p, rfl⟩
  unfold straight
  rw [dif_pos hex, m.pillow_injective hex.choose_spec, symm_apply_apply, symm_apply_apply]

/-- No list at a corner from a vertex to itself. -/
theorem straight_self {flip : α → α} {L : T.Tet → Fin 4 → Fin 4 → List α}
    (hL : ∀ t a, L t a a = []) (t' : T'.Tet) (a : Fin 4) : m.straight flip L t' a a = [] := by
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨v, rfl⟩ := (m.label p).surjective a
    rw [m.straight_pillow]
    fin_cases v <;> rfl
  · rw [m.straight_keep, hL]

/-- An outer side of the pillow is crossed as the cut face. -/
theorem fromCorner_straightList {flip : α → α} (hflip : Function.Involutive flip)
    (L : T.Tet → Fin 4 → Fin 4 → List α) (i : Fin 2) {v c d : Fin 4} (hv : v ≠ cavityApex i)
    (hc : c ≠ cavityApex i) (hd : d ≠ cavityApex i) (hvc : v ≠ c) (hvd : v ≠ d) (hcd : c ≠ d) :
    m.straightList flip L v c ++ (m.straightList flip L v d).reverse.map flip =
      m.faceCrossings flip L i v c d := by
  fin_cases i <;> fin_cases v <;> fin_cases c <;> fin_cases d <;>
    simp [cavityApex] at hv hc hd hvc hvd hcd <;>
    simp [straightList, faceCrossings, fromCorner, hflip.comp_self]

/-- Both sides of a cut face are crossed in the same way. -/
theorem fromCorner_cutSide {flip : α → α} {L : T.Tet → Fin 4 → Fin 4 → List α}
    (hL : IsFitted flip L) (p i : Fin 2) {v c d : Fin 4} (hv : v ≠ cavityApex i)
    (hc : c ≠ cavityApex i) (hd : d ≠ cavityApex i) (hvc : v ≠ c) (hvd : v ≠ d) (hcd : c ≠ d) :
    fromCorner flip L (m.cutSide p i).1 (m.cutMap p i v) (m.cutMap p i c) (m.cutMap p i d) =
      m.faceCrossings flip L i v c d := by
  fin_cases p
  · rfl
  have hne : ∀ u, u ≠ cavityApex i → m.cutMap 0 i u ≠ (m.cutSide 0 i).2 := fun u hu e =>
    hu ((m.cutMap 0 i).injective (e.trans (m.cutMap_apex 0 i).symm))
  have e := hL (m.cutSide 0 i).1 (m.cutSide 0 i).2 _ _ _ (hne v hv) (hne c hc) (hne d hd)
    ((m.cutMap 0 i).injective.ne hvc) ((m.cutMap 0 i).injective.ne hvd)
    ((m.cutMap 0 i).injective.ne hcd)
  simp only [m.neighbourSide_cutSide, ← Perm.mul_apply, m.gluingPerm_cutSide] at e
  exact e

/-- Straight lists fit. -/
theorem isFitted_straight {flip : α → α} (hflip : Function.Involutive flip)
    {L : T.Tet → Fin 4 → Fin 4 → List α} (hL : IsFitted flip L) :
    IsFitted flip (m.straight flip L) := by
  intro t' b a c d hab hcb hdb hac had hcd
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨o, rfl⟩ := (m.label p).surjective b
    obtain ⟨v, rfl⟩ := (m.label p).surjective a
    obtain ⟨w, rfl⟩ := (m.label p).surjective c
    obtain ⟨x, rfl⟩ := (m.label p).surjective d
    rcases apex_cases o with ho | ⟨i, rfl⟩
    · obtain ⟨h1, h2⟩ := m.glue_pillow_inner p o ho
      simp only [h1, h2, fromCorner, Perm.mul_apply, Perm.inv_def, symm_apply_apply,
        m.straight_pillow]
    · obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
      have hne : ∀ u u', m.label p u ≠ m.label p u' → u ≠ u' := fun u u' h e => h (congrArg _ e)
      simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply]
      have e := m.fromCorner_cutSide hL p i (hne _ _ hab) (hne _ _ hcb) (hne _ _ hdb) (hne _ _ hac)
        (hne _ _ had) (hne _ _ hcd)
      simp only [fromCorner, m.straight_keep, m.straight_pillow] at e ⊢
      rw [e, m.fromCorner_straightList hflip L i (hne _ _ hab) (hne _ _ hcb) (hne _ _ hdb)
        (hne _ _ hac) (hne _ _ had) (hne _ _ hcd)]
  · rcases m.cut_or_glue_keep t b with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
    · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
      obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hpi
      obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
      obtain ⟨w, rfl⟩ := (m.cutMap p i).surjective c
      obtain ⟨x, rfl⟩ := (m.cutMap p i).surjective d
      obtain ⟨h1, h2⟩ := m.glue_cutSide p i
      have hne : ∀ u, m.cutMap p i u ≠ (m.cutSide p i).2 → u ≠ cavityApex i := fun u h e =>
        h (e ▸ m.cutMap_apex p i)
      have hne' : ∀ u u', m.cutMap p i u ≠ m.cutMap p i u' → u ≠ u' := fun u u' h e =>
        h (congrArg _ e)
      simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply]
      have e := m.fromCorner_cutSide hL p i (hne _ hab) (hne _ hcb) (hne _ hdb) (hne' _ _ hac)
        (hne' _ _ had) (hne' _ _ hcd)
      simp only [fromCorner, m.straight_keep, m.straight_pillow] at e ⊢
      rw [e, m.fromCorner_straightList hflip L i (hne _ hab) (hne _ hcb) (hne _ hdb) (hne' _ _ hac)
        (hne' _ _ had) (hne' _ _ hcd)]
    · simp only [hn, hg, fromCorner, m.straight_keep]
      exact hL t b a c d hab hcb hdb hac had hcd

/-- A map of the entries that commutes with reversal commutes with going straight. -/
theorem straight_map {flip : α → α} {flip' : β → β} (f : α → β)
    (hf : ∀ x, f (flip x) = flip' (f x)) (L : T.Tet → Fin 4 → Fin 4 → List α) (t' : T'.Tet)
    (a c : Fin 4) : m.straight flip' (fun t u v => (L t u v).map f) t' a c =
      (m.straight flip L t' a c).map f := by
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨v, rfl⟩ := (m.label p).surjective a
    obtain ⟨w, rfl⟩ := (m.label p).surjective c
    rw [m.straight_pillow, m.straight_pillow]
    fin_cases v <;> fin_cases w <;>
      simp [straightList, faceCrossings, fromCorner, Function.comp_def, hf]
  · rw [m.straight_keep, m.straight_keep]

/-- Zero weights stay zero. -/
theorem forall_mem_straight {L : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)}
    (hL : ∀ t a c, ∀ x ∈ L t a c, x.2 = 0) (t' : T'.Tet) (a c : Fin 4) :
    ∀ x ∈ m.straight DartSurface.negItem L t' a c, x.2 = 0 := by
  intro x hx
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨v, rfl⟩ := (m.label p).surjective a
    obtain ⟨w, rfl⟩ := (m.label p).surjective c
    rw [m.straight_pillow] at hx
    have hf : ∀ i u u' u'', ∀ y ∈ m.faceCrossings DartSurface.negItem L i u u' u'', y.2 = 0 := by
      intro i u u' u'' y hy
      simp only [faceCrossings, fromCorner, List.mem_append, List.mem_map, List.mem_reverse] at hy
      rcases hy with hy | ⟨z, hz, rfl⟩
      · exact hL _ _ _ _ hy
      · simp [DartSurface.negItem, hL _ _ _ _ hz]
    fin_cases v <;> fin_cases w <;> simp [straightList] at hx <;> exact hf _ _ _ _ _ hx
  · exact hL _ _ _ _ (m.straight_keep _ L t a c ▸ hx)

/-- Fitting lists with the lengths of straight ones restrict to fitting lists, and are straight. -/
theorem eq_straight_of_length {flip : α → α} (hflip : Function.Involutive flip)
    {W : T'.Tet → Fin 4 → Fin 4 → List α} (hW : IsFitted flip W) {flip₀ : β → β}
    {L₀ : T.Tet → Fin 4 → Fin 4 → List β}
    (hlen : ∀ p v w, (W (m.pillow p) (m.label p v) (m.label p w)).length =
      (m.straightList flip₀ L₀ v w).length) :
    IsFitted flip (fun t => W (m.keep t).1) ∧ W = m.straight flip fun t => W (m.keep t).1 := by
  let P (p : Fin 2) (v w : Fin 4) := W (m.pillow p) (m.label p v) (m.label p w)
  have hnil : ∀ p v w, m.straightList flip₀ L₀ v w = [] → P p v w = [] := fun p v w h =>
    List.eq_nil_of_length_eq_zero ((hlen p v w).trans (by rw [h]; rfl))
  have hl : ∀ v w, (P 1 v w).length = (P 0 v w).length := fun v w =>
    (hlen 1 v w).trans (hlen 0 v w).symm
  have hin : ∀ o v c d, o = 0 ∨ o = 1 → v ≠ o → c ≠ o → d ≠ o → v ≠ c → v ≠ d → c ≠ d →
      P 1 v c ++ (P 1 v d).reverse.map flip = P 0 v c ++ (P 0 v d).reverse.map flip := by
    intro o v c d ho hv hc hd hvc hvd hcd
    have e := hW (m.pillow 0) (m.label 0 o) _ _ _ ((m.label 0).injective.ne hv)
      ((m.label 0).injective.ne hc) ((m.label 0).injective.ne hd) ((m.label 0).injective.ne hvc)
      ((m.label 0).injective.ne hvd) ((m.label 0).injective.ne hcd)
    simp only [(m.glue_pillow_inner 0 o ho).1, (m.glue_pillow_inner 0 o ho).2, Perm.mul_apply,
      Perm.inv_def, symm_apply_apply] at e
    exact e
  -- the two new tetrahedra carry equal lists
  have hP : ∀ v w, P 1 v w = P 0 v w := by
    have two : ∀ o v c d, o = 0 ∨ o = 1 → v ≠ o → c ≠ o → d ≠ o → v ≠ c → v ≠ d → c ≠ d →
        P 1 v c = P 0 v c ∧ P 1 v d = P 0 v d := by
      intro o v c d ho hv hc hd hvc hvd hcd
      obtain ⟨e1, e2⟩ := List.append_inj (hin o v c d ho hv hc hd hvc hvd hcd) (hl v c)
      exact ⟨e1, List.reverse_injective (List.map_injective_iff.2 hflip.injective e2)⟩
    have nil : ∀ v w, m.straightList flip₀ L₀ v w = [] → P 1 v w = P 0 v w := fun v w h =>
      (hnil 1 v w h).trans (hnil 0 v w h).symm
    have g0 := two 1 0 2 3 (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have g1 := two 0 1 2 3 (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have g2 := two 1 2 0 3 (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have g3 := two 1 3 0 2 (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    intro v w
    fin_cases v <;> fin_cases w <;>
      first
      | exact nil _ _ rfl
      | exact g0.1
      | exact g0.2
      | exact g1.1
      | exact g1.2
      | exact g2.1
      | exact g3.1
  have hPp : ∀ p v w, P p v w = P 0 v w := fun p v w => by
    fin_cases p
    · rfl
    · exact hP v w
  -- an outer side of the pillow has the crossings of the cut side
  have hout : ∀ p i v c d, v ≠ cavityApex i → c ≠ cavityApex i → d ≠ cavityApex i → v ≠ c →
      v ≠ d → c ≠ d → fromCorner flip (fun t => W (m.keep t).1) (m.cutSide p i).1
        (m.cutMap p i v) (m.cutMap p i c) (m.cutMap p i d) =
          P 0 v c ++ (P 0 v d).reverse.map flip := by
    intro p i v c d hv hc hd hvc hvd hcd
    have e := hW (m.pillow p) (m.label p (cavityApex i)) _ _ _ ((m.label p).injective.ne hv)
      ((m.label p).injective.ne hc) ((m.label p).injective.ne hd) ((m.label p).injective.ne hvc)
      ((m.label p).injective.ne hvd) ((m.label p).injective.ne hcd)
    simp only [(m.glue_pillow_outer p i).1, (m.glue_pillow_outer p i).2, Perm.mul_apply,
      Perm.inv_def, symm_apply_apply] at e
    exact e.trans (by rw [← hPp p v c, ← hPp p v d]; rfl)
  have hR : IsFitted flip (fun t => W (m.keep t).1) := by
    intro t b a c d hab hcb hdb hac had hcd
    rcases m.cut_or_glue_keep t b with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
    · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
      obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hpi
      obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
      obtain ⟨w, rfl⟩ := (m.cutMap p i).surjective c
      obtain ⟨x, rfl⟩ := (m.cutMap p i).surjective d
      have hne : ∀ u, m.cutMap p i u ≠ (m.cutSide p i).2 → u ≠ cavityApex i := fun u h e =>
        h (e ▸ m.cutMap_apex p i)
      have hne' : ∀ u u', m.cutMap p i u ≠ m.cutMap p i u' → u ≠ u' := fun u u' h e =>
        h (congrArg _ e)
      simp only [m.neighbourSide_cutSide, ← Perm.mul_apply, m.gluingPerm_cutSide]
      rw [hout (p + 1) i v w x (hne _ hab) (hne _ hcb) (hne _ hdb) (hne' _ _ hac) (hne' _ _ had)
        (hne' _ _ hcd), hout p i v w x (hne _ hab) (hne _ hcb) (hne _ hdb) (hne' _ _ hac)
        (hne' _ _ had) (hne' _ _ hcd)]
    · have e := hW (m.keep t).1 b a c d hab hcb hdb hac had hcd
      simp only [hn, hg] at e
      exact e
  refine ⟨hR, funext fun t' => funext fun a => funext fun c => ?_⟩
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨v, rfl⟩ := (m.label p).surjective a
    obtain ⟨w, rfl⟩ := (m.label p).surjective c
    rw [m.straight_pillow]
    show P p v w = _
    rw [hPp]
    have single : ∀ i v c d, v ≠ cavityApex i → c ≠ cavityApex i → d ≠ cavityApex i → v ≠ c →
        v ≠ d → c ≠ d → m.straightList flip₀ L₀ v d = [] →
          P 0 v c = m.faceCrossings flip (fun t => W (m.keep t).1) i v c d := by
      intro i v c d hv hc hd hvc hvd hcd h
      exact (by rw [hnil 0 v d h]; simp :
        P 0 v c = P 0 v c ++ (P 0 v d).reverse.map flip).trans
          (hout 0 i v c d hv hc hd hvc hvd hcd).symm
    fin_cases v <;> fin_cases w <;>
      first
      | exact hnil _ _ _ rfl
      | exact single 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) rfl
      | exact single 1 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) rfl
      | exact single 0 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) rfl
      | exact single 1 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) rfl
      | exact single 0 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) rfl
      | exact single 1 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) rfl
  · rw [m.straight_keep]

/-- The multicurve that goes straight through the pillow. -/
def straightCurve (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) (γ : T.NormalMulticurve) :
    T'.NormalMulticurve :=
  (m.isFitted_straight Bool.not_not (γ.isFitted hT)).toMulticurve hT' (m.straight_self γ.arcs_self)

variable (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) (γ : T.NormalMulticurve)

/-- The arcs in an old tetrahedron are kept. -/
theorem straightCurve_keep (t : T.Tet) (a c : Fin 4) :
    (m.straightCurve hT hT' γ).arcs (m.keep t).1 a c = γ.arcs t a c :=
  m.straight_keep _ _ t a c

/-- Fitting weights before the move go straight to fitting weights after it. -/
theorem map_fst_straight {W : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)}
    (hfst : ∀ t a c, (W t a c).map Prod.fst = γ.arcs t a c) (t' : T'.Tet) (a c : Fin 4) :
    (m.straight DartSurface.negItem W t' a c).map Prod.fst =
      (m.straightCurve hT hT' γ).arcs t' a c := by
  rw [← m.straight_map (flip' := not) Prod.fst fun _ => rfl]
  simp only [hfst]
  rfl

/-- Weights of the straight multicurve restrict to weights before the move. -/
theorem restrict_weights {W : T'.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)}
    (hW : IsFitted DartSurface.negItem W)
    (hfst : ∀ t a c, (W t a c).map Prod.fst = (m.straightCurve hT hT' γ).arcs t a c) :
    IsFitted DartSurface.negItem (fun t => W (m.keep t).1) ∧
      (∀ t a c, (W (m.keep t).1 a c).map Prod.fst = γ.arcs t a c) ∧
      W = m.straight DartSurface.negItem fun t => W (m.keep t).1 := by
  obtain ⟨h1, h2⟩ := m.eq_straight_of_length (fun p => by simp [DartSurface.negItem]) hW
    (flip₀ := not) (L₀ := γ.arcs) fun p v w => by
      rw [← List.length_map (f := Prod.fst), hfst]
      exact congrArg List.length (m.straight_pillow not γ.arcs p v w)
  exact ⟨h1, fun t a c => (hfst _ a c).trans (m.straightCurve_keep hT hT' γ t a c), h2⟩

open Classical in
/-- Every component after the move passes through an old triangle. -/
theorem exists_keep_sameComponent {t' : T'.Tet} {a' c' : Fin 4} {i' : ℕ}
    (hi : i' < ((m.straightCurve hT hT' γ).arcs t' a' c').length) :
    ∃ t a c, ∃ i < (γ.arcs t a c).length,
      (m.straightCurve hT hT' γ).SameComponent (t', a', c', i') ((m.keep t).1, a, c, i) := by
  obtain ⟨W, hW, hfst, -, hnz⟩ := (m.straightCurve hT hT' γ).exists_componentList hT' hi
  obtain ⟨-, hR, hWR⟩ := m.restrict_weights hT hT' γ hW hfst
  by_contra! hnone
  have hzero : ∀ t a c, ∀ x ∈ W (m.keep t).1 a c, x.2 = 0 := by
    intro t a c x hx
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    have hl : i < (γ.arcs t a c).length := by rwa [← hR, List.length_map]
    by_contra hne
    refine hnone t a c i hl ((hnz _ a c i (by rwa [m.straightCurve_keep hT hT' γ])).1 ?_)
    simpa [weightAt, List.getElem?_eq_getElem hi'] using hne
  refine (hnz t' a' c' i' hi).2 (.refl _) ?_
  have hl : i' < (W t' a' c').length := by
    rw [← List.length_map (f := Prod.fst), hfst]; exact hi
  have hmem : (W t' a' c')[i'] ∈ W t' a' c' := List.getElem_mem hl
  have := m.forall_mem_straight hzero t' a' c' (W t' a' c')[i'] (by rw [← hWR]; exact hmem)
  simpa [weightAt, List.getElem?_eq_getElem hl] using this

/-- Old arcs lie on one component after the move when they do before it, and conversely. -/
theorem sameComponent_keep_iff {t u : T.Tet} {a c b d : Fin 4} {i j : ℕ}
    (hi : i < (γ.arcs t a c).length) (hj : j < (γ.arcs u b d).length) :
    (m.straightCurve hT hT' γ).SameComponent ((m.keep t).1, a, c, i) ((m.keep u).1, b, d, j) ↔
      γ.SameComponent (t, a, c, i) (u, b, d, j) := by
  have hi' : i < ((m.straightCurve hT hT' γ).arcs (m.keep t).1 a c).length := by
    rwa [m.straightCurve_keep]
  have hj' : j < ((m.straightCurve hT hT' γ).arcs (m.keep u).1 b d).length := by
    rwa [m.straightCurve_keep]
  constructor <;> intro h
  · obtain ⟨W, hW, hfst, -, hnz⟩ := γ.exists_componentList hT hi
    have hflip : Function.Involutive DartSurface.negItem := fun p => by simp [DartSurface.negItem]
    have hk : ∀ v x y k, weightAt (m.straight DartSurface.negItem W) ((m.keep v).1, x, y, k) =
        weightAt W (v, x, y, k) := fun v x y k => by
      simp [weightAt, m.straight_keep]
    have := (m.isFitted_straight hflip hW).weightAt_eq_zero_iff
      (m.map_fst_straight hT hT' γ hfst) h
    rw [hk, hk] at this
    exact (hnz u b d j hj).1 fun h0 => (hnz t a c i hi).2 (.refl _) (this.2 h0)
  · obtain ⟨W, hW, hfst, -, hnz⟩ := (m.straightCurve hT hT' γ).exists_componentList hT' hi'
    obtain ⟨hR, hRfst, -⟩ := m.restrict_weights hT hT' γ hW hfst
    have := hR.weightAt_eq_zero_iff hRfst h
    exact (hnz _ b d j hj').1 fun h0 => (hnz _ a c i hi').2 (.refl _) (this.2 h0)

open Classical in
/-- Going straight keeps a multicurve essential. -/
theorem isEssential_straightCurve (hγ : γ.IsEssential) :
    (m.straightCurve hT hT' γ).IsEssential := by
  intro t' a' c' i' hi hmem
  obtain ⟨t, a, c, i, hy, hxy⟩ := m.exists_keep_sameComponent hT hT' γ hi
  rw [(m.straightCurve hT hT' γ).componentTurning_eq_of_sameComponent hxy] at hmem
  obtain ⟨W, hW, -, hsum, -⟩ := γ.exists_componentList hT hy
  refine hγ t a c i hy (m.mem_peripheralBoundaries_of_agree hT ?_ hmem fun u x y => ?_)
  · simpa only [hsum] using hW.sideFlux_mem_peripheralCycles hT
  have hturn : ∀ z, (m.straightCurve hT hT' γ).componentTurning ((m.keep t).1, a, c, i)
      (m.keep u).1 x z = γ.componentTurning (t, a, c, i) u x z := fun z => by
    unfold NormalMulticurve.componentTurning
    have e := m.straightCurve_keep hT hT' γ u x z
    refine Fintype.sum_equiv (finCongr (congrArg List.length e)) _ _ fun k => ?_
    simp only [finCongr_apply, Fin.val_cast]
    exact if_congr (m.sameComponent_keep_iff hT hT' γ hy (e ▸ k.2))
      (if_congr (by simp [e]) rfl rfl) rfl
  simp only [sideFlux, hturn]

include hT hT' in
/-- **An essential multicurve goes straight through the pillow to an essential one** of the
identified class, with the same turning numbers in the old tetrahedra, none at the pair of the
common edge and equal ones at equally named pairs of the new tetrahedra. -/
theorem exists_straight (hγ : γ.IsEssential) :
    ∃ γ' : T'.NormalMulticurve, γ'.IsEssential ∧
      m.Identifies γ.homologyClass γ'.homologyClass ∧
      (∀ t j, γ'.turningNumber (m.keep t).1 j = γ.turningNumber t j) ∧
      (∀ p, γ'.turningNumber (m.pillow p) (m.pillowType p 0) = 0) ∧
      ∀ k, γ'.turningNumber (m.pillow 1) (m.pillowType 1 k) =
        γ'.turningNumber (m.pillow 0) (m.pillowType 0 k) := by
  have hcorner : ∀ t a c, (m.straightCurve hT hT' γ).cornerTurning (m.keep t).1 a c =
      γ.cornerTurning t a c := fun t a c => congrArg signedCount (m.straightCurve_keep hT hT' γ t a c)
  have hpillow : ∀ p v w, (m.straightCurve hT hT' γ).cornerTurning (m.pillow p) (m.label p v)
      (m.label p w) = signedCount (m.straightList not γ.arcs v w) := fun p v w =>
    congrArg signedCount (m.straight_pillow not γ.arcs p v w)
  refine ⟨m.straightCurve hT hT' γ, m.isEssential_straightCurve hT hT' γ hγ,
    ⟨⟨_, γ.sideFlux_mem_peripheralCycles⟩, ⟨_, NormalMulticurve.sideFlux_mem_peripheralCycles _⟩,
      rfl, rfl, fun t a b => by simp only [sideFlux, hcorner]⟩,
    fun t j => by simp only [NormalMulticurve.turningNumber, hcorner], fun p => ?_, fun k => ?_⟩
  · rw [pillowType, NormalMulticurve.turningNumber_leadingEdge]
    simp only [Perm.mul_apply, hpillow, show namedOrder 0 = 1 by decide, Perm.one_apply]
    rfl
  · simp only [pillowType, NormalMulticurve.turningNumber_leadingEdge, Perm.mul_apply, hpillow]

end ZeroTwoMove

end TuraevViro.GluedTetrahedra

end
