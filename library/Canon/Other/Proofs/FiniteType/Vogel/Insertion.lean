import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Connected
import Mathlib.Data.Fintype.Inv
import Mathlib.Tactic.Abel

/-!
# Inserting a diagram with three fixed legs at a trivalent vertex

## Main definitions

* `Canon.FiniteType.ThreePointSpace`: connected diagrams on three fixed points modulo AS and IHX.
* `Canon.FiniteType.JacobiDiagram.insert`: the diagram with a vertex replaced by such a diagram.
-/

namespace Canon.FiniteType

namespace JacobiDiagram

/-- A diagram without skeleton is a connected diagram on three fixed points: it is connected and
has exactly one leg at each of the points `0`, `1`, `2`.

-/
def IsThreePointDiagram (P : JacobiDiagram (Skeleton.circles 0) (Fin 3)) : Prop :=
  P.IsConnected ∧ Function.Bijective P.colour

section ThreePoint

variable {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}

/-- In a connected diagram on three points every leg ends at an internal vertex. -/
theorem IsThreePointDiagram.mate_legEnd (hP : P.IsThreePointDiagram) (j : Fin P.numLegs) :
    (P.mate (legEnd j)).isLeft := by
  rcases hm : P.mate (legEnd j) with q | x | k
  · rfl
  · exact x.1.elim Fin.elim0 Fin.elim0
  · have closed : ∀ b, P.Reach (legEnd j) b → b = legEnd j ∨ b = legEnd k := by
      intro b hb
      induction hb with
      | refl => exact Or.inl rfl
      | tail _ hadj ih =>
        rcases hadj with hadj | ⟨w, i, i', rfl, rfl⟩
        · rcases ih with rfl | rfl
          · exact Or.inr (hadj.symm.trans hm)
          · exact Or.inl (hadj.symm.trans (by rw [legEnd, ← hm, mate_mate]))
        · rcases ih with h | h <;> cases h
    have hsub : ∀ l, l = j ∨ l = k := fun l ↦ by
      simpa using closed (legEnd l) (hP.1.2 _ _)
    have hcard : Fintype.card (Fin P.numLegs) = 3 :=
      (Fintype.card_of_bijective hP.2).trans (Fintype.card_fin 3)
    have : Fintype.card (Fin P.numLegs) ≤ 2 := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card (t := {j, k}) fun l _ ↦ by simpa using hsub l).trans
        Finset.card_le_two
    omega

/-- The internal end next to the leg at the point `i`. -/
def threePointEnd (hP : P.IsThreePointDiagram) (i : Fin 3) : Fin P.numVertices × Fin 3 :=
  (P.mate (legEnd (Fintype.bijInv hP.2 i))).getLeft (hP.mate_legEnd _)

theorem mate_threePointEnd (hP : P.IsThreePointDiagram) (i : Fin 3) :
    P.mate (.inl (P.threePointEnd hP i)) = legEnd (Fintype.bijInv hP.2 i) := by
  rw [threePointEnd, Sum.inl_getLeft, mate_mate]

theorem threePointEnd_injective (hP : P.IsThreePointDiagram) :
    Function.Injective (P.threePointEnd hP) := by
  intro i i' h
  have := congrArg (fun q ↦ P.mate (.inl q)) h
  simp only [mate_threePointEnd, Sum.inr.injEq] at this
  simpa [Fintype.rightInverse_bijInv hP.2 _] using congrArg P.colour this

end ThreePoint

variable {X : Skeleton} {C : Type*} (D : JacobiDiagram X C) (v : Fin D.numVertices)
  {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}

/-- The ends which remain when `P` replaces the vertex `v` of `D`: those of `D` away from `v` and
those at the internal vertices of `P`. -/
abbrev InsertEnd (P : JacobiDiagram (Skeleton.circles 0) (Fin 3)) : Type :=
  {a : D.Ends // ∀ i, a ≠ vertexEnd v i} ⊕ (Fin P.numVertices × Fin 3)

/-- An end of `D` seen after the replacement: the `i`-th end at `v` becomes the internal end of
`P` next to the point `i`. -/
def replaceEnd (hP : P.IsThreePointDiagram) : D.Ends → D.InsertEnd v P
  | .inl (w, i) =>
    if h : w = v then .inr (P.threePointEnd hP i)
    else .inl ⟨vertexEnd w i, fun j hj ↦ h (congrArg Prod.fst (Sum.inl.inj hj))⟩
  | .inr x => .inl ⟨.inr x, fun _ h ↦ by cases h⟩

theorem replaceEnd_injective (hP : P.IsThreePointDiagram) :
    Function.Injective (D.replaceEnd v hP) := by
  rintro (⟨w, i⟩ | x) (⟨w', i'⟩ | x') h <;> simp only [replaceEnd] at h <;> (try split_ifs at h)
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq] at h
  · rw [‹w = v›, ‹w' = v›, threePointEnd_injective hP h]
  all_goals simp_all

theorem replaceEnd_coe (hP : P.IsThreePointDiagram)
    (a : {a : D.Ends // ∀ i, a ≠ vertexEnd v i}) : D.replaceEnd v hP a = .inl a := by
  obtain ⟨⟨w, i⟩ | x, ha⟩ := a
  · have : w ≠ v := fun h ↦ ha i (by rw [h])
    simp [replaceEnd, this]
  · rfl

/-- The edges after the replacement. -/
def insertMate (hP : P.IsThreePointDiagram) : D.InsertEnd v P → D.InsertEnd v P
  | .inl a => D.replaceEnd v hP (D.mate a)
  | .inr q =>
    match P.mate (.inl q) with
    | .inl q' => .inr q'
    | .inr (.inl x) => x.1.elim Fin.elim0 Fin.elim0
    | .inr (.inr j) => D.replaceEnd v hP (D.mate (vertexEnd v (P.colour j)))

theorem insertMate_replaceEnd (hP : P.IsThreePointDiagram) (b : D.Ends) :
    D.insertMate v hP (D.replaceEnd v hP b) = D.replaceEnd v hP (D.mate b) := by
  rcases b with ⟨w, i⟩ | x
  · by_cases h : w = v
    · subst h
      simp only [replaceEnd, dite_true, insertMate, mate_threePointEnd]
      rw [Fintype.rightInverse_bijInv hP.2 i]
    · simp [replaceEnd, h, insertMate]
  · rfl

theorem insertMate_involutive (hP : P.IsThreePointDiagram) :
    Function.Involutive (D.insertMate v hP) := by
  rintro (a | q)
  · rw [insertMate, insertMate_replaceEnd, mate_mate, replaceEnd_coe]
  · rcases hm : P.mate (.inl q) with q' | x | j
    · simp only [insertMate, hm]
      rw [← hm, mate_mate]
    · exact x.1.elim Fin.elim0 Fin.elim0
    · simp only [insertMate, hm]
      have h : D.insertMate v hP (D.replaceEnd v hP (D.mate (vertexEnd v (P.colour j)))) =
          D.replaceEnd v hP (vertexEnd v (P.colour j)) := by
        rw [insertMate_replaceEnd, mate_mate]
      refine h.trans ?_
      have : P.threePointEnd hP (P.colour j) = q := by
        apply Sum.inl_injective (β := (Σ x, Fin (P.numPoints x)) ⊕ Fin P.numLegs)
        rw [← P.mate_mate (.inl (P.threePointEnd hP (P.colour j))), mate_threePointEnd,
          Fintype.leftInverse_bijInv hP.2 j, legEnd, ← hm, mate_mate]
      simp [replaceEnd, this]

theorem insertMate_ne (hP : P.IsThreePointDiagram) (e : D.InsertEnd v P) :
    D.insertMate v hP e ≠ e := by
  intro he
  rcases e with a | q
  · exact D.mate_ne a (D.replaceEnd_injective v hP
      ((he.trans (D.replaceEnd_coe v hP a).symm)))
  · rcases hm : P.mate (.inl q) with q' | x | j
    · simp only [insertMate, hm, Sum.inr.injEq] at he
      exact P.mate_ne (.inl q) (he ▸ hm)
    · exact x.1.elim Fin.elim0 Fin.elim0
    · simp only [insertMate, hm] at he
      have h := insertMate_replaceEnd D v hP (D.mate (vertexEnd v (P.colour j)))
      rw [he, mate_mate] at h
      simp only [insertMate, hm] at h
      exact D.mate_ne _ (D.replaceEnd_injective v hP h)

/-- The number in the new diagram of an old vertex other than `v`. -/
def keptVertex (w : Fin D.numVertices) (h : w ≠ v) : Fin (D.numVertices - 1) :=
  ⟨if w < v then w else w - 1, by
    have := v.2; have := w.2; have := Fin.val_ne_of_ne h
    split_ifs <;> omega⟩

/-- The numbering of the ends after the replacement: the vertices of `D` other than `v` come
first, in their old order, and those of `P` follow. -/
def insertEnd (P : JacobiDiagram (Skeleton.circles 0) (Fin 3)) :
    D.InsertEnd v P → End (D.numVertices - 1 + P.numVertices) D.numPoints D.numLegs
  | .inl ⟨.inl (w, i), h⟩ =>
    vertexEnd (Fin.castAdd _ (D.keptVertex v w fun e ↦ h i (by rw [e]))) i
  | .inl ⟨.inr x, _⟩ => .inr x
  | .inr (q, i) => vertexEnd (Fin.natAdd _ q) i

theorem insertEnd_bijective (P : JacobiDiagram (Skeleton.circles 0) (Fin 3)) :
    Function.Bijective (D.insertEnd v P) := by
  constructor
  · rintro (⟨⟨w, i⟩ | x, h⟩ | ⟨q, i⟩) (⟨⟨w', i'⟩ | x', h'⟩ | ⟨q', i'⟩) e <;>
      simp only [insertEnd, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
        Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, keptVertex] at e
    · obtain ⟨e, rfl⟩ := And.imp_right Fin.ext e
      have hw : (w : ℕ) ≠ v := fun e ↦ h i (by rw [Fin.ext e])
      have hw' : (w' : ℕ) ≠ v := fun e ↦ h' i (by rw [Fin.ext e])
      have : w = w' := by
        ext
        split_ifs at e <;> omega
      subst this
      rfl
    · have := q'.2; have := w.2; have := v.2
      have hw : (w : ℕ) ≠ v := fun e ↦ h i (by rw [Fin.ext e])
      split_ifs at e <;> omega
    · subst e; rfl
    · have := q.2; have := w'.2; have := v.2
      have hw : (w' : ℕ) ≠ v := fun e ↦ h' i' (by rw [Fin.ext e])
      split_ifs at e <;> omega
    · obtain ⟨e, e'⟩ := e
      rw [Fin.ext (Nat.add_left_cancel e), Fin.ext e']
  · rintro (⟨u, i⟩ | x)
    · induction u using Fin.addCases with
      | left u =>
        let w : Fin D.numVertices := ⟨if (u : ℕ) < v then u else u + 1, by
          have := u.2; have := v.2; split_ifs <;> omega⟩
        have hw : (w : ℕ) ≠ v := by simp only [w]; split_ifs <;> omega
        refine ⟨.inl ⟨vertexEnd w i, fun j hj ↦ hw (by rw [(Prod.mk.inj (Sum.inl.inj hj)).1])⟩, ?_⟩
        simp only [insertEnd, Sum.inl.injEq, Prod.mk.injEq, and_true]
        ext
        simp only [Fin.val_castAdd, keptVertex, w, Fin.lt_def]
        split_ifs <;> omega
      | right q => exact ⟨.inr (q, i), rfl⟩
    · exact ⟨.inl ⟨.inr x, fun _ h ↦ by cases h⟩, rfl⟩

/-- The diagram obtained from `D` by removing the vertex `v` and putting the connected three-point
diagram `P` in its place: the edge at the end `i` of `v` now leads to where the leg at the point
`i` of `P` was.


-/
def insert (P : JacobiDiagram (Skeleton.circles 0) (Fin 3)) (hP : P.IsThreePointDiagram) :
    JacobiDiagram X C :=
  ofBijection D.colour (D.insertMate v hP) (D.insertMate_involutive v hP) (D.insertMate_ne v hP)
    (D.insertEnd v P) (D.insertEnd_bijective v P)

section Transport

variable {P' : JacobiDiagram (Skeleton.circles 0) (Fin 3)}
  (e : Fin P.numVertices × Fin 3 → Fin P'.numVertices × Fin 3) (τ : Fin P.numLegs → Fin P'.numLegs)

/-- The map of ends given by a map of internal ends and a map of legs. -/
def threePointEndMap : P.Ends → P'.Ends :=
  Sum.map e (Sum.elim (fun x ↦ x.1.elim Fin.elim0 Fin.elim0) fun j ↦ .inr (τ j))

/-- A map of three-point diagrams gives a map between the results of inserting them. -/
theorem insertMate_map (hP : P.IsThreePointDiagram) (hP' : P'.IsThreePointDiagram)
    (hτ : ∀ j, P'.colour (τ j) = P.colour j)
    (hmate : ∀ a, threePointEndMap e τ (P.mate a) = P'.mate (threePointEndMap e τ a))
    (a : D.InsertEnd v P) :
    Sum.map id e (D.insertMate v hP a) = D.insertMate v hP' (Sum.map id e a) := by
  have hport : ∀ i, e (P.threePointEnd hP i) = P'.threePointEnd hP' i := by
    intro i
    have hinv : τ (Fintype.bijInv hP.2 i) = Fintype.bijInv hP'.2 i := hP'.2.1 <| by
      rw [hτ, Fintype.rightInverse_bijInv hP.2 i, Fintype.rightInverse_bijInv hP'.2 i]
    apply Sum.inl_injective (β := (Σ x, Fin (P'.numPoints x)) ⊕ Fin P'.numLegs)
    apply P'.mate_involutive.injective
    rw [mate_threePointEnd, ← hinv]
    have := hmate (.inl (P.threePointEnd hP i))
    rw [mate_threePointEnd] at this
    exact this.symm
  have hrep : ∀ b, Sum.map id e (D.replaceEnd v hP b) = D.replaceEnd v hP' b := by
    rintro (⟨w, i⟩ | x)
    · by_cases h : w = v
      · simp [replaceEnd, h, hport]
      · simp [replaceEnd, h]
    · rfl
  rcases a with a | q
  · exact hrep _
  · have := hmate (.inl q)
    rcases hm : P.mate (.inl q) with q' | x | j <;> rw [hm] at this
    · simp only [threePointEndMap, Sum.map_inl] at this
      simp [insertMate, hm, ← this]
    · exact x.1.elim Fin.elim0 Fin.elim0
    · simp only [threePointEndMap, Sum.map_inl, Sum.map_inr, Sum.elim_inr] at this
      simp [insertMate, hm, ← this, hrep, hτ]

theorem mate_insert (hP : P.IsThreePointDiagram) (a : D.InsertEnd v P) :
    (D.insert v P hP).mate (D.insertEnd v P a) = D.insertEnd v P (D.insertMate v hP a) :=
  congrArg (fun z ↦ D.insertEnd v P (D.insertMate v hP z))
    (Fintype.leftInverse_bijInv (D.insertEnd_bijective v P) a)

end Transport

/-- The isomorphism of the results of inserting isomorphic diagrams at one vertex. -/
def insertIso {P' : JacobiDiagram (Skeleton.circles 0) (Fin 3)} (hP : P.IsThreePointDiagram)
    (hP' : P'.IsThreePointDiagram) (e : P.Iso P') : (D.insert v P hP).Iso (D.insert v P' hP') where
  vertexEquiv := finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) e.vertexEquiv).trans
    finSumFinEquiv)
  rotation := Fin.append (fun _ ↦ 0) e.rotation
  numPoints_eq := rfl
  pointPerm _ := 1
  isRenumbering := ⟨fun _ ↦ ⟨0, (pow_zero _).symm⟩, fun _ ↦ rfl⟩
  legEquiv := Equiv.refl _
  colour_comp _ := rfl
  mate_comm a := by
    obtain ⟨a, rfl⟩ := (D.insertEnd_bijective v P).2 a
    have key : ∀ b, relabelEnd (finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _)
        e.vertexEquiv).trans finSumFinEquiv)) (Fin.append (fun _ ↦ 0) e.rotation)
        (rfl : D.numPoints = D.numPoints) (fun x ↦ ⇑(1 : Equiv.Perm (Fin (D.numPoints x))))
        (Equiv.refl _) (D.insertEnd v P b) =
          D.insertEnd v P' (Sum.map id (fun q ↦ (e.vertexEquiv q.1, q.2 + e.rotation q.1)) b) := by
      rintro (⟨⟨w, i⟩ | ⟨x, p⟩ | j, h⟩ | ⟨q, i⟩) <;> simp [insertEnd, relabelEnd]
    have hlegs : ∀ a, relabelEnd e.vertexEquiv e.rotation e.numPoints_eq (fun x ↦ e.pointPerm x)
        e.legEquiv a = threePointEndMap (fun q ↦ (e.vertexEquiv q.1, q.2 + e.rotation q.1))
          e.legEquiv a := by
      rintro (q | ⟨x, p⟩ | j)
      · rfl
      · exact x.elim Fin.elim0 Fin.elim0
      · rfl
    have hm := fun a ↦ by simpa only [hlegs] using e.mate_comm a
    rw [mate_insert]
    refine (key _).trans ?_
    rw [D.insertMate_map v _ _ hP hP' e.colour_comp hm]
    exact (mate_insert D v hP' _).symm.trans (congrArg _ (key _).symm)

/-- The permutation of the ends of the result induced by a permutation of the internal ends of
the inserted diagram. -/
noncomputable def insertPerm (g : Equiv.Perm (Fin P.numVertices × Fin 3)) :
    Equiv.Perm (End (D.numVertices - 1 + P.numVertices) D.numPoints D.numLegs) :=
  (Equiv.ofBijective _ (D.insertEnd_bijective v P)).permCongr
    ((Equiv.refl _).sumCongr g)

theorem insert_rewire (g : Equiv.Perm P.Ends) (g₀ : Equiv.Perm (Fin P.numVertices × Fin 3))
    (hg : ∀ q, g (.inl q) = .inl (g₀ q)) (hg' : ∀ j, g (.inr j) = .inr j)
    (hP : P.IsThreePointDiagram) (hP' : (P.rewire g).IsThreePointDiagram) :
    D.insert v (P.rewire g) hP' = (D.insert v P hP).rewire (D.insertPerm v g₀) := by
  have hmap : ∀ a, threePointEndMap (P' := P.rewire g) g₀ id a = g a := by
    rintro (q | ⟨x, p⟩ | j)
    · exact (hg q).symm
    · exact x.elim Fin.elim0 Fin.elim0
    · exact (hg' _).symm
  have hend : ∀ c, D.insertEnd v (P.rewire g) c = D.insertEnd v P c := by
    rintro (⟨_ | _, _⟩ | ⟨_, _⟩) <;> rfl
  have hperm : ∀ c, D.insertPerm v g₀ (D.insertEnd v P c) = D.insertEnd v P (Sum.map id g₀ c) := by
    intro c
    simp [insertPerm, Equiv.permCongr_apply]
  have main : ∀ c, (D.insert v (P.rewire g) hP').mate
      (D.insertEnd v (P.rewire g) (Sum.map id g₀ c)) =
        D.insertPerm v g₀ ((D.insert v P hP).mate (D.insertEnd v P c)) := by
    intro c
    refine ((D.mate_insert v hP' _).trans ?_).trans (congrArg _ (D.mate_insert v hP c).symm)
    rw [hperm, hend]
    congr 1
    refine (D.insertMate_map (P' := P.rewire g) v g₀ id hP hP' (fun _ ↦ rfl) (fun a ↦ ?_) c).symm
    rw [hmap, hmap]
    simp [JacobiDiagram.rewire]
  have main' : ∀ a, (D.insert v (P.rewire g) hP').mate a =
      D.insertPerm v g₀ ((D.insert v P hP).mate ((D.insertPerm v g₀).symm a)) := by
    intro a
    obtain ⟨b, rfl⟩ := (D.insertEnd_bijective v (P.rewire g)).2 a
    obtain ⟨c, rfl⟩ : ∃ c, Sum.map id g₀ c = b :=
      ((Equiv.refl {a : D.Ends // ∀ i, a ≠ vertexEnd v i}).sumCongr g₀).surjective b
    have hs : (D.insertPerm v g₀).symm (D.insertEnd v (P.rewire g) (Sum.map id g₀ c)) =
        D.insertEnd v P c := (Equiv.symm_apply_eq _).2 ((hend _).trans (hperm c).symm)
    exact (main c).trans
      (congrArg (fun z ↦ D.insertPerm v g₀ ((D.insert v P hP).mate z)) hs.symm)
  have ext_mate : ∀ {n : ℕ} {k : X.Component → ℕ} {l : ℕ} {col : Fin l → C}
      {m m' : End n k l → End n k l} {h₁ h₂ h₁' h₂'}, m = m' →
      (⟨n, k, l, col, m, h₁, h₂⟩ : JacobiDiagram X C) = ⟨n, k, l, col, m', h₁', h₂'⟩ := by
    intros
    subst_vars
    rfl
  exact ext_mate (funext main')

theorem insertPerm_swap (w : Fin P.numVertices) (i j : Fin 3) :
    D.insertPerm v (Equiv.swap (w, i) (w, j) : Equiv.Perm (Fin P.numVertices × Fin 3)) =
      Equiv.swap (vertexEnd (Fin.natAdd _ w) i) (vertexEnd (Fin.natAdd _ w) j) := by
  refine Equiv.ext fun a ↦ ?_
  obtain ⟨b, rfl⟩ := (D.insertEnd_bijective v P).2 a
  simp only [insertPerm, Equiv.permCongr_apply, Equiv.ofBijective_symm_apply_apply,
    Equiv.ofBijective_apply]
  rw [Equiv.sumCongr_apply]
  rcases b with b | q
  · refine (Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) (fun h ↦ ?_)).symm <;>
      exact Sum.inl_ne_inr ((D.insertEnd_bijective v P).1 (h.trans rfl : D.insertEnd v P (.inl b) =
        D.insertEnd v P (.inr (_, _))))
  · exact ((D.insertEnd_bijective v P).1.comp Sum.inr_injective).swap_apply (w, i) (w, j) q |>.symm

theorem insertPerm_mul (g h : Equiv.Perm (Fin P.numVertices × Fin 3)) :
    D.insertPerm v (g * h) = D.insertPerm v g * D.insertPerm v h := by
  refine Equiv.ext fun a ↦ ?_
  simp [insertPerm, Equiv.permCongr_apply, Sum.map_map]

/-- The internal part of the cycle of an IHX relation. -/
def ihxInner (u : Fin P.numVertices) (i : Fin 3) (w : Fin P.numVertices) (j : Fin 3) :
    Equiv.Perm (Fin P.numVertices × Fin 3) :=
  Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1)

theorem swap_inl (p q : Fin P.numVertices × Fin 3) :
    (∀ a, Equiv.swap (.inl p : P.Ends) (.inl q) (.inl a) = .inl (Equiv.swap p q a)) ∧
      ∀ x, Equiv.swap (.inl p : P.Ends) (.inl q) (.inr x) = .inr x :=
  ⟨fun a ↦ Sum.inl_injective.swap_apply p q a,
    fun _ ↦ Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl⟩

theorem insertPerm_ihxInner (u : Fin P.numVertices) (i : Fin 3) (w : Fin P.numVertices)
    (j : Fin 3) (hP : P.IsThreePointDiagram) :
    D.insertPerm v (ihxInner u i w j) =
      (D.insert v P hP).ihxCycle (Fin.natAdd _ u) i (Fin.natAdd _ w) j := by
  rw [ihxInner, insertPerm_mul, insertPerm_swap]
  congr 1
  refine Equiv.ext fun a ↦ ?_
  obtain ⟨b, rfl⟩ := (D.insertEnd_bijective v P).2 a
  simp only [insertPerm, Equiv.permCongr_apply, Equiv.ofBijective_symm_apply_apply,
    Equiv.ofBijective_apply, Equiv.sumCongr_apply]
  rcases b with b | q
  · refine (Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) (fun h ↦ ?_)).symm <;>
      exact Sum.inl_ne_inr ((D.insertEnd_bijective v P).1 (h.trans rfl : D.insertEnd v P (.inl b) =
        D.insertEnd v P (.inr (_, _))))
  · exact ((D.insertEnd_bijective v P).1.comp Sum.inr_injective).swap_apply
      (u, i + 2) (w, j + 1) q |>.symm

/-- Isomorphisms, AS and IHX keep the property of being a diagram on three points. -/
theorem isStablePredicate_isThreePointDiagram : IsStablePredicate IsThreePointDiagram :=
  isStablePredicate_connected_bijective

end JacobiDiagram

open JacobiDiagram

/-- The module `A(3 points)conn`: connected diagrams on three fixed points modulo AS and IHX.

-/
abbrev ThreePointSpace (R : Type*) [CommRing R] : Type _ :=
  JacobiModule R IsThreePointDiagram

/-- The structures of `JacobiModule`, as shortcuts for the space itself. -/
noncomputable instance (R : Type*) [CommRing R] : AddCommGroup (ThreePointSpace R) := inferInstance

noncomputable instance (R : Type*) [CommRing R] : Module R (ThreePointSpace R) := inferInstance

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*} {Q : JacobiDiagram X C → Prop}

/-- Insertion at the vertex `v` of `D`, extended linearly to combinations of three-point diagrams
modulo AS and IHX, with values in any module `JacobiModule R Q` that has all the results.


-/
noncomputable def insertion (D : JacobiDiagram X C) (v : Fin D.numVertices)
    (hQ : ∀ P hP, Q (D.insert v P hP)) : ThreePointSpace R →ₗ[R] JacobiModule R Q :=
  JacobiModule.lift (fun P ↦ JacobiModule.mk (D.insert v P.1 P.2) (hQ _ P.2)) <|
    linearCombination_relation_eq_zero isStablePredicate_isThreePointDiagram _
      (fun P P' e ↦ JacobiModule.mk_eq_of_iso _ _ (D.insertIso v P.2 P'.2 e))
      (by
        rintro ⟨P, hP⟩ ⟨_, hP'⟩ w rfl
        have hflip : D.insert v (P.flipVertex w) hP' =
            (D.insert v P hP).flipVertex (Fin.natAdd _ w) := by
          refine (D.insert_rewire v (Equiv.swap (vertexEnd w 1) (vertexEnd w 2))
            (Equiv.swap (w, 1) (w, 2)) (swap_inl _ _).1 (swap_inl _ _).2 hP hP').trans ?_
          rw [insertPerm_swap]
          rfl
        rw [JacobiModule.mk, JacobiModule.mk, ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inl (Or.inr ⟨D.insert v P hP, Fin.natAdd _ w, by rw [hflip]⟩)))
      (by
        rintro ⟨P, hP⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
        have hg : ∀ q, P.ihxCycle u i w j (.inl q) = .inl (ihxInner u i w j q) := fun q ↦ by
          rw [ihxCycle, Equiv.Perm.mul_apply, (swap_inl _ _).1, (swap_inl _ _).1]
          rfl
        have hg' : ∀ x, P.ihxCycle u i w j (.inr x) = .inr x := fun x ↦ by
          rw [ihxCycle, Equiv.Perm.mul_apply, (swap_inl _ _).2, (swap_inl _ _).2]
        have e₁ := D.insert_rewire v (P.ihxCycle u i w j) (ihxInner u i w j) hg hg' hP h₁
        have e₂ := D.insert_rewire v (P.ihxCycle u i w j * P.ihxCycle u i w j)
          (ihxInner u i w j * ihxInner u i w j) (fun q ↦ by simp [hg]) (fun x ↦ by simp [hg'])
          hP h₂
        rw [D.insertPerm_mul] at e₂
        rw [D.insertPerm_ihxInner v u i w j hP] at e₁ e₂
        rw [JacobiModule.mk, JacobiModule.mk, JacobiModule.mk, ← map_add,
          ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        refine Or.inl (Or.inr ⟨D.insert v P hP, Fin.natAdd _ u, i, Fin.natAdd _ w, j,
          fun h ↦ huw (Fin.natAdd_injective _ _ h), ?_, ?_⟩)
        rotate_left
        · rw [e₁, e₂]
          rfl
        have hq : D.insertMate v hP (.inr (u, i)) = .inr (w, j) := by
          have he' : P.mate (.inl (u, i)) = .inl (w, j) := he
          simp [insertMate, he']
        exact (D.mate_insert v hP (.inr (u, i))).trans (by rw [hq]; rfl))

@[simp]
theorem insertion_mk (D : JacobiDiagram X C) (v : Fin D.numVertices)
    (hQ : ∀ P hP, Q (D.insert v P hP)) (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hP : P.IsThreePointDiagram) :
    insertion (R := R) D v hQ (JacobiModule.mk P hP) =
      JacobiModule.mk (D.insert v P hP) (hQ P hP) :=
  JacobiModule.lift_mk _ _ _ _

end Canon.FiniteType
