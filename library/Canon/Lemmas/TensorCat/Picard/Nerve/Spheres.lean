/-
Spheres of dimensions one and two of the nerve.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereTwist

/-!
# Spheres of dimensions one and two

The sphere values of dimensions one and two are surjective, and a sphere with trivial value
bounds.

* `TensorCat.BimodClass.exists_edgeValue_eq`, `TensorCat.BimodClass.exists_triangleValue_eq`:
  every value occurs.
* `TensorCat.BimodClass.exists_face_eq_of_edgeValue_eq_one`,
  `TensorCat.BimodClass.exists_face_eq_of_triangleValue_eq_one`: spheres with trivial value bound.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory FinBimodCat

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C} {v : S.Simplex (Fin 1)}

namespace Simplex.IsSphere

variable {n : ℕ} {x : S.Simplex (Fin (n + 2))}

/-- A sphere is degenerate along a map that misses a vertex. -/
theorem pullback_eq_const (hx : x.IsSphere v) {ι : Type} [Preorder ι] (g : ι →o Fin (n + 2))
    {u : Fin (n + 2)} (h : ∀ a, g a ≠ u) : x.pullback S g = const v ι := by
  choose g' hg' using fun a => Fin.exists_succAbove_eq (h a)
  let g'' : ι →o Fin (n + 1) := ⟨g', fun a b hab =>
    Fin.succAbove_le_succAbove_iff.1 (((hg' a).trans_le (g.monotone hab)).trans_eq (hg' b).symm)⟩
  have e : (SimplexCategory.δ u).toOrderHom.comp g'' = g := OrderHom.ext _ _ (funext hg')
  rw [← e]
  exact congrArg (fun y => Simplex.pullback S y g'') (hx u)

/-- The edges of a sphere at vertices that miss a vertex. -/
theorem edge_eq (hx : x.IsSphere v) {i j : Fin (n + 2)} (p : i ≤ j) {u : Fin (n + 2)}
    (hi : i ≠ u) (hj : j ≠ u) : x.edge i j p = v.edge 0 0 le_rfl :=
  edge_congr (hx.pullback_eq_const (pairMap p) (u := u) fun a => by fin_cases a <;> assumption)
    (i := 0) (j := 1) (by decide)

end Simplex.IsSphere

/-- The vertex `v` on the boundary of a simplex. -/
def degenerateBoundary (v : S.Simplex (Fin 1)) (n : ℕ) : PartialSimplex S (Fin (n + 2)) where
  Mem f := ∃ u, ∀ a, f a ≠ u
  mem_comp g := fun ⟨u, hu⟩ => ⟨u, fun a => hu (g a)⟩
  simplex _ _ := Simplex.const v _
  simplex_comp _ _ _ := rfl

/-- The boundary of a simplex with last face a sphere and the other faces degenerate. -/
def sphereCap {n : ℕ} (s : S.Simplex (Fin (n + 2))) (hs : s.IsSphere v) :
    PartialSimplex S (Fin (n + 3)) where
  Mem f := ∃ u, ∀ a, f a ≠ u
  mem_comp g := fun ⟨u, hu⟩ => ⟨u, fun a => hu (g a)⟩
  simplex {m} f _ :=
    if h : ∀ a, f a ≠ Fin.last (n + 2) then
      s.pullback S ⟨fun a => (f a).castPred (h a), fun _ _ hab => f.monotone hab⟩
    else Simplex.const v _
  simplex_comp f hf g := by
    by_cases h : ∀ a, f a ≠ Fin.last (n + 2)
    · rw [dif_pos h]
      refine (dif_pos ?_).trans ?_
      · exact fun a => h (g a)
      · rfl
    · rw [dif_neg h]
      by_cases h' : ∀ a, f.comp g a ≠ Fin.last (n + 2)
      · refine (dif_pos h').trans ?_
        obtain ⟨u, hu⟩ := hf
        have hu' : u ≠ Fin.last (n + 2) := fun e => h fun a => e ▸ hu a
        exact hs.pullback_eq_const _ (u := u.castPred hu') fun a e =>
          hu (g a) (Fin.castPred_inj (hi := h' a) (hj := hu').1 e)
      · exact (dif_neg h').trans rfl

theorem hasVertices_degenerateBoundary (v : S.Simplex (Fin 1)) (n : ℕ) :
    (degenerateBoundary v n).HasVertices := fun a =>
  (exists_ne a).imp fun _ hu _ => hu.symm

theorem hasVertices_sphereCap {n : ℕ} {s : S.Simplex (Fin (n + 2))} (hs : s.IsSphere v) :
    (sphereCap s hs).HasVertices := fun a =>
  (exists_ne a).imp fun _ hu _ => hu.symm

theorem face_eq_of_extends_degenerateBoundary {n : ℕ} {z : S.Simplex (Fin (n + 2))}
    (hz : (degenerateBoundary v n).Extends z) : z.IsSphere v := fun u =>
  hz (SimplexCategory.δ u).toOrderHom ⟨u, Fin.succAbove_ne u⟩

theorem sphereCap_simplex_last {n : ℕ} {s : S.Simplex (Fin (n + 2))} (hs : s.IsSphere v)
    (hm : (sphereCap s hs).Mem (SimplexCategory.δ (Fin.last (n + 2))).toOrderHom) :
    (sphereCap s hs).simplex (SimplexCategory.δ (Fin.last (n + 2))).toOrderHom hm = s := by
  refine (dif_pos fun a => Fin.succAbove_ne _ a).trans ?_
  exact congrArg (Simplex.pullback S s) (show _ = OrderHom.id from OrderHom.ext _ _
    (funext fun a => Fin.ext (by simp [SimplexCategory.δ])))

theorem sphereCap_simplex_of_ne {n : ℕ} {s : S.Simplex (Fin (n + 2))} (hs : s.IsSphere v)
    {u : Fin (n + 3)} (hu : u ≠ Fin.last (n + 2))
    (hm : (sphereCap s hs).Mem (SimplexCategory.δ u).toOrderHom) :
    (sphereCap s hs).simplex (SimplexCategory.δ u).toOrderHom hm = Simplex.const v _ := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hu.symm
  exact dif_neg fun h => h a ha

theorem face_eq_of_extends_sphereCap {n : ℕ} {s : S.Simplex (Fin (n + 2))} {hs : s.IsSphere v}
    {z : S.Simplex (Fin (n + 3))} (hz : (sphereCap s hs).Extends z) :
    z.face (Fin.last (n + 2)) = s ∧ ∀ u ≠ Fin.last (n + 2), z.face u = Simplex.const v _ := by
  refine ⟨?_, fun u hu => ?_⟩
  · exact (hz (SimplexCategory.δ _).toOrderHom ⟨_, Fin.succAbove_ne _⟩).trans
      (sphereCap_simplex_last hs _)
  · exact (hz (SimplexCategory.δ u).toOrderHom ⟨_, Fin.succAbove_ne u⟩).trans
      (sphereCap_simplex_of_ne hs hu _)

variable {E : S.Obj} {L₀ : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)}

theorem nonempty_assocIso_of_heq {c : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)}
    {M₁ M₂ M₃ MP MQ T : S.Obj}
    {cP : Composite (S.toBimod M₁) (S.toBimod M₂) (S.toBimod MP)}
    {cX : Composite (S.toBimod MP) (S.toBimod M₃) (S.toBimod T)}
    {cQ : Composite (S.toBimod M₂) (S.toBimod M₃) (S.toBimod MQ)}
    {cY : Composite (S.toBimod M₁) (S.toBimod MQ) (S.toBimod T)}
    (e₁ : M₁ = E) (e₂ : M₂ = E) (e₃ : M₃ = E) (e₄ : MP = E) (e₅ : MQ = E) (e₆ : T = E)
    (hP : HEq cP c) (hX : HEq cX L₀) (hQ : HEq cQ L₀) (hY : HEq cY L₀)
    (a : Nonempty (AssocIso c L₀ L₀ L₀)) : Nonempty (AssocIso cP cX cQ cY) := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hY
  exact a

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]

omit v in
theorem GroupPresentation.sphereAut_congr (pres : S.GroupPresentation P)
    {hL : S.IsComposite L₀} {c c' : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)}
    (h : c = c') (hc : S.IsComposite c) (hc' : S.IsComposite c') :
    pres.sphereAut hL hc = pres.sphereAut hL hc' := by
  subst h
  rfl

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]

/-- A partial simplex on at most four vertices extends, given objects, composites and
associativity isomorphisms where it is not given. -/
theorem PartialSimplex.exists_extends_fin {N : ℕ} (hN : N ≤ 4) {Q : PartialSimplex S (Fin N)}
    (hv : Q.HasVertices) (pres : S.GroupPresentation P)
    (e : ∀ i j : Fin N, i ≤ j → S.Obj) (he : Q.EdgesExtend e)
    (c₀ : ∀ {i j l : Fin N} (p : i < j) (q : j < l), ¬ Q.Mem (tripleMap p.le q.le) →
      Composite (S.toBimod (e i j p.le)) (S.toBimod (e j l q.le))
        (S.toBimod (e i l (p.le.trans q.le))))
    (hc₀ : ∀ {i j l : Fin N} (p : i < j) (q : j < l) (hm : ¬ Q.Mem (tripleMap p.le q.le)),
      S.IsComposite (c₀ p q hm))
    (hT : ∀ x : SimplexFrame S (Fin N), Q.FrameExtends x → x.edge = e →
      ∀ {i j l m : Fin N} (p : i < j) (q : j < l) (r : l < m),
        ¬ Q.Mem (quadMap p.le q.le r.le) → Nonempty (x.Tetrahedron p.le q.le r.le)) :
    ∃ z : S.Simplex (Fin N), Q.Extends z ∧ z.edge = e ∧
      ∀ {i j l : Fin N} (p : i < j) (q : j < l) (hm : ¬ Q.Mem (tripleMap p.le q.le)),
        HEq (z.triangle p.le q.le) (c₀ p q hm) := by
  obtain ⟨t, hx, ht, hu, hc⟩ := PartialSimplex.exists_unital_frame hv pres e he c₀ hc₀
  obtain ⟨y, hy, hy'⟩ := PartialSimplex.exists_preExtends_of_square hx hu ht
    fun {i j l m} p q r hm =>
      ((SimplexFrame.mk e t).nonempty_tetrahedron_iff hx pres p.le q.le r.le).1
        (hT _ ht rfl p q r hm)
  obtain ⟨z, hz, hz'⟩ := PartialSimplex.exists_extends_of_defect hv hy'
    (by rw [hy]; exact hx) fun {i j l m n} p q r s _ => by omega
  refine ⟨z, hz, congrArg SimplexFrame.edge (hz'.trans hy), fun p q hm => ?_⟩
  exact (PartialSimplex.heq_frame_triangle (hz'.trans hy) p.le q.le).trans
    (heq_of_eq (hc p q hm))

variable (pres : S.GroupPresentation P)

/-- **Every class is the value of a loop.** -/
theorem exists_edgeValue_eq (v : S.Simplex (Fin 1)) (g : Skeleton P) :
    ∃ x : S.Simplex (Fin 2), x.IsSphere v ∧ edgeValue pres x = g := by
  obtain ⟨M, rfl⟩ := GroupPresentation.classOf_surjective (pres := pres) g
  obtain ⟨z, hz, he, -⟩ := (degenerateBoundary v 0).exists_extends_fin (by norm_num)
    (hasVertices_degenerateBoundary v 0) pres
    (fun i j _ => if i = j then v.edge 0 0 le_rfl else M)
    (fun f ⟨u, hu⟩ i j h => (if_pos (by have := hu i; have := hu j; omega)).symm)
    (fun p q _ => absurd p (by omega)) (fun p q _ => absurd p (by omega))
    (fun _ _ _ {i j l m} p q r _ => by omega)
  refine ⟨z, face_eq_of_extends_degenerateBoundary hz, ?_⟩
  unfold edgeValue
  rw [he]
  exact congrArg _ (if_neg (by decide))

/-- **A loop with trivial class bounds.** -/
theorem exists_face_eq_of_edgeValue_eq_one {x : S.Simplex (Fin 2)}
    (hx : x.IsSphere v) (h : edgeValue pres x = 1) :
    ∃ y : S.Simplex (Fin 3), y.face 2 = x ∧ ∀ i ≠ 2, y.face i = Simplex.const v _ := by
  classical
  let E₀ := v.edge 0 0 le_rfl
  have hE : pres.classOf E₀ = 1 :=
    GroupPresentation.classOf_eq_one (v.triangle_isComposite (le_refl 0) (le_refl 0))
  let e : ∀ i j : Fin 3, i ≤ j → S.Obj := fun i j _ =>
    if i = 0 ∧ j = 1 then x.edge 0 1 (by decide) else E₀
  have hc : ∀ {i j l : Fin 3} (p : i < j) (q : j < l),
      ∃ c : Composite (S.toBimod (e i j p.le)) (S.toBimod (e j l q.le))
        (S.toBimod (e i l (p.le.trans q.le))), S.IsComposite c := by
    intro i j l p q
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 := by omega
    refine GroupPresentation.exists_isComposite_of_classOf (pres := pres) ?_
    change edgeValue pres x * pres.classOf E₀ = pres.classOf E₀
    rw [h, one_mul]
  have he : (sphereCap x hx).EdgesExtend e := by
    intro n f ⟨u, hu⟩ i j p
    have hp := f.monotone p
    by_cases hl : ∀ a, f a ≠ Fin.last 2
    · refine (Simplex.edge_congr (dif_pos hl) p).trans ?_
      change x.edge ((f i).castPred (hl i)) ((f j).castPred (hl j)) _ = _
      by_cases hij : f i = 0 ∧ f j = 1
      · simp only [e, hij.1, hij.2]
        rfl
      · simp only [e, if_neg hij]
        have h₁ := hl i
        have h₂ := hl j
        obtain ⟨w, hw⟩ := exists_ne ((f i).castPred (hl i))
        refine hx.edge_eq _ hw.symm (ne_of_eq_of_ne ?_ hw.symm)
        simp only [Fin.ext_iff, Fin.val_last, ne_eq, Fin.coe_castPred] at hij h₁ h₂ ⊢
        rw [Fin.le_def] at hp
        simp only [Fin.val_zero, Fin.val_one] at hij
        omega
    · push Not at hl
      obtain ⟨a, ha⟩ := hl
      refine (Simplex.edge_congr (dif_neg fun h => h a ha) p).trans ?_
      have h₁ := hu a
      have h₂ := hu i
      have h₃ := hu j
      have hn : ¬(f i = 0 ∧ f j = 1) := fun ⟨e₁, e₂⟩ => by
        rw [ha] at h₁
        rw [e₁] at h₂
        rw [e₂] at h₃
        fin_cases u <;> simp_all
      simp only [e, if_neg hn]
      rfl
  obtain ⟨z, hz, -, -⟩ := (sphereCap x hx).exists_extends_fin (by norm_num)
    (hasVertices_sphereCap hx) pres e he (fun p q _ => (hc p q).choose)
    (fun p q _ => (hc p q).choose_spec) (fun _ _ _ {i j l m} p q r _ => by omega)
  exact ⟨z, face_eq_of_extends_sphereCap hz⟩

/-- **Every automorphism of the unit is the value of a 2-sphere.** -/
theorem exists_triangleValue_eq (v : S.Simplex (Fin 1)) (g : Aut (𝟙_ P)) :
    ∃ (x : S.Simplex (Fin 3)) (hx : x.IsSphere v), triangleValue pres hx = g := by
  obtain ⟨c, hc, rfl⟩ := GroupPresentation.exists_sphereAut_eq (pres := pres)
    (v.triangle_isComposite (le_refl 0) (le_refl 0)) g
  obtain ⟨z, hz, -, ht⟩ := (degenerateBoundary v 1).exists_extends_fin (by norm_num)
    (hasVertices_degenerateBoundary v 1) pres (fun _ _ _ => v.edge 0 0 le_rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ => c) (fun _ _ _ => hc)
    (fun _ _ _ {i j l m} p q r _ => by omega)
  refine ⟨z, face_eq_of_extends_degenerateBoundary hz, ?_⟩
  refine GroupPresentation.sphereAut_congr pres (eq_of_heq ((castComposite_heq ..).trans ?_)) _ _
  refine ht (i := 0) (j := 1) (l := 2) (by decide) (by decide) fun ⟨u, hu⟩ => hu u ?_
  fin_cases u <;> rfl

/-- **A 2-sphere with trivial automorphism bounds.** -/
theorem exists_face_eq_of_triangleValue_eq_one {x : S.Simplex (Fin 3)}
    (hx : x.IsSphere v) (h : triangleValue pres hx = 1) :
    ∃ y : S.Simplex (Fin 4), y.face 3 = x ∧ ∀ i ≠ 3, y.face i = Simplex.const v _ := by
  have hA := GroupPresentation.nonempty_assocIso_of_sphereAut_eq_one _ _
    (v.tetrahedron (le_refl 0) (le_refl 0) (le_refl 0)) h
  have htri : ∀ {i j l : Fin 4} (p : i ≤ j) (q : j ≤ l),
      (sphereCap x hx).Mem (tripleMap p q) := fun {i j l} p q => by
    obtain ⟨u, i', j', l', rfl, rfl, rfl⟩ := exists_lifts_tetrahedron i j l
    exact ⟨u, fun a => by fin_cases a <;> exact Fin.succAbove_ne u _⟩
  have he : (sphereCap x hx).EdgesExtend fun _ _ _ => v.edge 0 0 le_rfl := by
    intro n f _ i j p
    by_cases hl : ∀ a, f a ≠ Fin.last 3
    · refine (Simplex.edge_congr (dif_pos hl) p).trans ?_
      obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {(f i).castPred (hl i), (f j).castPred (hl j)}) (t := (Finset.univ : Finset (Fin 3)))
        (lt_of_le_of_lt Finset.card_le_two (by simp))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact hx.edge_eq _ (Ne.symm hw.2.1) (Ne.symm hw.2.2)
    · exact Simplex.edge_congr (dif_neg hl) p
  refine ((sphereCap x hx).exists_extends_fin (N := 4) (by norm_num)
    (hasVertices_sphereCap hx) pres (fun _ _ _ => v.edge 0 0 le_rfl) (fun f => he f)
    (fun p q hm => absurd (htri p.le q.le) hm)
    (fun p q hm => absurd (htri p.le q.le) hm) ?_).elim
    fun z hz => ⟨z, face_eq_of_extends_sphereCap hz.1⟩
  intro y hy hye i j l m p q r _
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by omega
  have hf : ∀ u, y.pullback (SimplexCategory.δ u).toOrderHom = _ := fun u =>
    hy (SimplexCategory.δ u).toOrderHom ⟨u, Fin.succAbove_ne u⟩
  have hd : ∀ u ≠ Fin.last 3, y.pullback (SimplexCategory.δ u).toOrderHom =
      (Simplex.const v (Fin 3)).toFrame := fun u hu =>
    (hf u).trans (congrArg Simplex.toFrame (sphereCap_simplex_of_ne hx hu _))
  have hl : y.pullback (SimplexCategory.δ (Fin.last 3)).toOrderHom = x.toFrame :=
    (hf _).trans (congrArg Simplex.toFrame (sphereCap_simplex_last hx _))
  have hE : ∀ (a b : Fin 4) (p : a ≤ b), y.edge a b p = v.edge 0 0 le_rfl := fun a b p => by
    rw [hye]
  exact nonempty_assocIso_of_heq (hE ..) (hE ..) (hE ..) (hE ..) (hE ..) (hE ..)
    ((PartialSimplex.heq_frame_triangle hl (i := 0) (j := 1) (l := 2) (by decide) (by decide)).trans
      (castComposite_heq ..).symm)
    (PartialSimplex.heq_frame_triangle (hd 1 (by decide)) (i := 0) (j := 1) (l := 2) (by decide)
      (by decide))
    (PartialSimplex.heq_frame_triangle (hd 0 (by decide)) (i := 0) (j := 1) (l := 2) (by decide)
      (by decide))
    (PartialSimplex.heq_frame_triangle (hd 2 (by decide)) (i := 0) (j := 1) (l := 2) (by decide)
      (by decide)) hA

end TensorCat.BimodClass

end
