/-
The 2–3 move as a change of the triangulation of a bipyramid.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Canon.Lemmas.Topology.TetrahedralGluing.Surgery

/-!
# The 2–3 move in the glued space

A bipyramid is cut into two tetrahedra by the triangle between its apexes, and into three by the
edge that joins the apexes.  Two gluings differ by a 2–3 move exactly when they triangulate one
space and are the same up to such a bipyramid.

## Main results

* `TetrahedralGluing.isMove23_iff_exists_homeomorph`: the move for named tetrahedra.
* `TetrahedralGluing.isTwoThreeMove_iff_exists_bipyramid`: the move up to isomorphism.
-/

open Equiv Set

namespace TetrahedralGluing

open Bipyramidal

/-- The corners of a bipyramid in space: the two apexes and the three corners of the triangle
between them.  The edge that joins the apexes meets the triangle in its centroid. -/
noncomputable def bipyramidCorner : Fin 2 ⊕ Fin 3 → Fin 3 → ℝ :=
  Sum.elim ![fun _ => 2 / 3, 0] fun j => Pi.single j 1

/-- The place in the bipyramid of the point `x` of a tetrahedron with the corners `v`. -/
noncomputable def bipyramidPoint (v : Fin 4 → Fin 2 ⊕ Fin 3) (x : stdSimplex ℝ (Fin 4)) :
    Fin 3 → ℝ :=
  ∑ a, x a • bipyramidCorner (v a)

/-- The corners of the old tetrahedron `i`: those of the triangle and the apex that is not `i`. -/
def oldCorner (i : Fin 2) : Fin 4 → Fin 2 ⊕ Fin 3 :=
  ![.inr 0, .inr 1, .inr 2, .inl i.rev]

/-- The corners of the new tetrahedron `k`: both apexes and the corners of the triangle without
the corner `k`. -/
def newCorner (k : Fin 3) : Fin 4 → Fin 2 ⊕ Fin 3 :=
  Function.update (oldCorner 0) k.castSucc (.inl 0)

/-- The place of a point of an old tetrahedron. -/
theorem bipyramidPoint_oldCorner (i : Fin 2) (x : stdSimplex ℝ (Fin 4)) (j : Fin 3) :
    bipyramidPoint (oldCorner i) x j = x j.castSucc + (if i = 0 then 0 else 2 / 3) * x 3 := by
  simp only [bipyramidPoint, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [oldCorner, bipyramidCorner] <;> ring

/-- The place of a point of a new tetrahedron. -/
theorem bipyramidPoint_newCorner (k : Fin 3) (y : stdSimplex ℝ (Fin 4)) (j : Fin 3) :
    bipyramidPoint (newCorner k) y j =
      (if j = k then 0 else y j.castSucc) + 2 / 3 * y k.castSucc := by
  simp only [bipyramidPoint, Fin.sum_univ_four]
  fin_cases k <;> fin_cases j <;>
    simp [newCorner, oldCorner, bipyramidCorner, Function.update] <;> ring

/-- Every point of an old tetrahedron lies in one of the new ones. -/
theorem exists_newCorner (i : Fin 2) (x : stdSimplex ℝ (Fin 4)) :
    ∃ k y, bipyramidPoint (oldCorner i) x = bipyramidPoint (newCorner k) y := by
  obtain ⟨k, hk⟩ := exists_least x
  refine ⟨k, newPoint i k x hk, funext fun j => ?_⟩
  rw [bipyramidPoint_oldCorner, bipyramidPoint_newCorner]
  rcases eq_or_ne j k with rfl | hjk
  · fin_cases i <;> simp [castSucc_ne_three] <;> ring
  · fin_cases i <;> simp [castSucc_ne_three, hjk] <;> ring

/-- Every point of a new tetrahedron lies in one of the old ones. -/
theorem exists_oldCorner (k : Fin 3) (y : stdSimplex ℝ (Fin 4)) :
    ∃ i x, bipyramidPoint (oldCorner i) x = bipyramidPoint (newCorner k) y := by
  rcases le_total (y k.castSucc) (y 3) with h | h
  · refine ⟨0, oldPoint k y, funext fun j => ?_⟩
    rw [bipyramidPoint_oldCorner, bipyramidPoint_newCorner]
    rcases eq_or_ne j k with rfl | hjk <;> simp [castSucc_ne_three, *]
  · refine ⟨1, oldPoint k y, funext fun j => ?_⟩
    rw [bipyramidPoint_oldCorner, bipyramidPoint_newCorner]
    rcases eq_or_ne j k with rfl | hjk <;>
      simp [castSucc_ne_three, abs_of_nonpos (sub_nonpos.2 h), *] <;> ring

variable {σ τ : Type}

/-- If a face is carried by a relabelling to another face, so that corresponding points have one
image, then the two faces are partners by this relabelling. -/
theorem partner_eq_of_mk_eq {G : TetrahedralGluing σ} {t t' : σ} {a : Fin 4} {ρ : Perm (Fin 4)}
    (hne : (t', ρ a) ≠ (t, a)) (h : ∀ x : stdSimplex ℝ (Fin 4), x a = 0 →
      (Quot.mk _ ⟨t, x⟩ : G.space) = Quot.mk _ ⟨t', relabelPoint ρ⁻¹ x⟩) :
    G.partner (t, a) = (t', ρ a) ∧ G.vertexMap (t, a) = ρ := by
  let x : stdSimplex ℝ (Fin 4) := ⟨fun c => ((c - a : Fin 4) : ℕ) / 6, fun c => by positivity, by
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    simp [Fin.sum_univ_four]
    norm_num⟩
  have hx : ∀ c, x c = ((c - a : Fin 4) : ℕ) / 6 := fun _ => rfl
  have hinj : ∀ c d, x c = x d → c = d := fun c d hcd => by
    rw [hx, hx, div_left_inj' (by norm_num), Nat.cast_inj] at hcd
    exact sub_left_injective (Fin.ext hcd)
  have hperm : ∀ π ρ : Perm (Fin 4), relabelPoint π⁻¹ x = relabelPoint ρ⁻¹ x → π = ρ := by
    intro π ρ he
    refine inv_injective (Equiv.ext fun c => hinj _ _ ?_)
    exact congrFun (congrArg Subtype.val he) c
  have hxa : x a = 0 := by simp [hx]
  have h0 : ∀ c, x c = 0 → c = a := fun c hc => hinj _ _ (hc.trans hxa.symm)
  set m : Σ _ : σ, stdSimplex ℝ (Fin 4) :=
    ⟨(G.partner (t, a)).1, relabelPoint (G.vertexMap (t, a))⁻¹ x⟩ with hm
  have hmem : (⟨t', relabelPoint ρ⁻¹ x⟩ : Σ _ : σ, stdSimplex ℝ (Fin 4)) ∈
      ({⟨t, x⟩, m} : Set _) := by
    refine mem_of_mk_eq (fun p hp q hpq => ?_) (Or.inl rfl) (h x hxa)
    rcases hp with rfl | rfl
    · exact Or.inr (eq_of_glued_of_unique h0 hpq)
    · refine Or.inl ((eq_of_glued_of_unique (a := (G.partner (t, a)).2) (fun c hc => ?_)
        hpq).trans ?_)
      · rw [← G.vertexMap_self (t, a)]
        exact Perm.inv_eq_iff_eq.1 (h0 _ hc)
      · simp only [hm, Prod.mk.eta, G.partner_partner, G.vertexMap_partner]
        exact Sigma.ext rfl (heq_of_eq (by ext c; simp))
  rcases hmem with he | he
  · obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 he
    have := hperm ρ 1 ((eq_of_heq hy).trans (by ext c; simp))
    exact absurd (by rw [this]; rfl) hne
  · obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 he
    obtain rfl := hperm _ _ (eq_of_heq hy)
    exact ⟨by rw [G.vertexMap_self], rfl⟩

variable {K : TetrahedralGluing (τ ⊕ Fin 2)} {L : TetrahedralGluing (τ ⊕ Fin 3)}

/-- Different outer faces become different faces after the move. -/
theorem move23Face_ne {f g : (τ ⊕ Fin 2) × Fin 4} (hf : f.1.isRight → f.2 ≠ 3)
    (hg : g.1.isRight → g.2 ≠ 3) (h : f ≠ g) :
    (move23Face f).1 ≠ (move23Face g).1 := by
  obtain ⟨t | i, a⟩ := f <;> obtain ⟨t' | i', a'⟩ := g
  · simpa [move23Face] using h
  · simp only [move23Face]
    split_ifs <;> simp
  · simp only [move23Face]
    split_ifs <;> simp
  · have key : ∀ (i i' : Fin 2) (a a' : Fin 4), a ≠ 3 → a' ≠ 3 → (i, a) ≠ (i', a') →
        (move23Face (τ := Empty) (.inr i, a)).1 ≠ (move23Face (.inr i', a')).1 := by
      decide
    have := key i i' a a' (hf rfl) (hg rfl) fun e => h (by simp_all)
    contrapose! this
    simp only [move23Face] at this ⊢
    split_ifs at this ⊢ <;> simp_all

/-- **The 2–3 move for named tetrahedra.**  The gluings `K` and `L` differ by the move exactly when
there is a homeomorphism of the glued spaces that is the identity on the common tetrahedra and
carries the two other tetrahedra of `K` to the three of `L` as two triangulations of one
bipyramid. -/
theorem isMove23_iff_exists_homeomorph :
    IsMove23 K L ↔ ∃ h : K.space ≃ₜ L.space,
      (∀ t x, h (Quot.mk _ ⟨.inl t, x⟩) = Quot.mk _ ⟨.inl t, x⟩) ∧
      ∀ i k x y, bipyramidPoint (oldCorner i) x = bipyramidPoint (newCorner k) y →
        h (Quot.mk _ ⟨.inr i, x⟩) = Quot.mk _ ⟨.inr k, y⟩ := by
  constructor
  · intro hm
    obtain ⟨φ, hφ, -⟩ := hm.exists_homeomorph_toTwo
    refine ⟨φ.symm, fun t x => φ.symm_apply_eq.2 (hφ ⟨.inl t, x⟩).symm, fun i k x y hxy =>
      φ.symm_apply_eq.2 ((?_ : _ = toTwo K _).trans (hφ ⟨.inr k, y⟩).symm)⟩
    have hc : ∀ j : Fin 3, x j.castSucc + (if i = 0 then 0 else 2 / 3) * x 3 =
        (if j = k then 0 else y j.castSucc) + 2 / 3 * y k.castSucc := fun j => by
      rw [← bipyramidPoint_oldCorner, hxy, bipyramidPoint_newCorner]
    have hx : x 0 + x 1 + x 2 + x 3 = 1 := (Fin.sum_univ_four (x : Fin 4 → ℝ)).symm.trans x.2.2
    have hy : y 0 + y 1 + y 2 + y 3 = 1 := (Fin.sum_univ_four (y : Fin 4 → ℝ)).symm.trans y.2.2
    have h3 : (if i = 0 then x 3 else -x 3) = y 3 - y k.castSucc := by
      have h0 := hc 0
      have h1 := hc 1
      have h2 := hc 2
      fin_cases i <;> fin_cases k <;> simp at h0 h1 h2 ⊢ <;> linarith
    have hx3 : 0 ≤ x 3 := x.2.1 3
    have hxy : oldPoint k y = x := by
      fin_cases i
      · have hle : y k.castSucc ≤ y 3 := by simp at h3; linarith
        refine ext_coord (fun j => ?_) ?_
        · have := hc j
          simp [castSucc_ne_three, min_eq_right hle] at this ⊢
          linarith
        · simp [abs_of_nonneg (sub_nonneg.2 hle)]
          simpa using h3.symm
      · have hle : y 3 ≤ y k.castSucc := by simp at h3; linarith
        refine ext_coord (fun j => ?_) ?_
        · have := hc j
          simp [castSucc_ne_three, min_eq_left hle] at this h3 ⊢
          linarith
        · simp [abs_of_nonpos (sub_nonpos.2 hle)]
          simp at h3
          linarith
    change (Quot.mk _ ⟨.inr i, x⟩ : K.space) = ite _ _ _
    rw [hxy]
    fin_cases i
    · rw [if_pos (by simp at h3; linarith)]
      rfl
    · split_ifs with hle
      · exact (mk_common_face hm x (le_antisymm (by simp at h3; linarith) hx3)).symm
      · rfl
  · rintro ⟨h, hl, hr⟩
    have h1 : K.partner (.inr 0, 3) = (.inr 1, 3) ∧ K.vertexMap (.inr 0, 3) = 1 := by
      refine partner_eq_of_mk_eq (ρ := 1) (by simp) fun x hx => h.injective ?_
      obtain ⟨k, y, hy⟩ := exists_newCorner 0 x
      rw [hr 0 k x y hy, hr 1 k _ y (hy ▸ funext fun j => by
        simp [bipyramidPoint_oldCorner, hx])]
    refine ⟨h1.1, h1.2, fun k l hkl => ?_, fun f hf => ?_⟩
    · have := partner_eq_of_mk_eq (G := L) (t := .inr k) (t' := .inr l) (a := l.castSucc)
        (ρ := swap k.castSucc l.castSucc) (by simp [hkl.symm]) fun y hy => by
          obtain ⟨i, x, hx⟩ := exists_oldCorner k y
          rw [← hr i k x y hx, hr i l x _ (hx.trans (funext fun j => ?_))]
          rw [bipyramidPoint_newCorner, bipyramidPoint_newCorner]
          rcases eq_or_ne j k with rfl | hjk
          · simp [hkl, hy]
          rcases eq_or_ne j l with rfl | hjl
          · simp [hkl.symm, hy]
          · simp [hjk, hjl, swap_apply_of_ne_of_ne]
      simpa using this
    have hK : (K.partner f).1.isRight → (K.partner f).2 ≠ 3 := by
      intro hr ha
      obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
      have h2 : ∀ i : Fin 2, K.partner (.inr i, 3) = (.inr i.rev, 3) :=
        Fin.forall_fin_two.2 ⟨h1.1, h1.1 ▸ K.partner_partner _⟩
      have hp : f = (.inr i.rev, 3) := by
        rw [← h2, ← hi, ← ha, Prod.mk.eta, K.partner_partner]
      exact hf (hp ▸ rfl) (hp ▸ rfl)
    have key : ∀ f : (τ ⊕ Fin 2) × Fin 4, (f.1.isRight → f.2 ≠ 3) →
        ∀ x : stdSimplex ℝ (Fin 4), x f.2 = 0 → h (Quot.mk _ ⟨f.1, x⟩) =
          Quot.mk _ ⟨(move23Face f).1.1, relabelPoint (move23Face f).2⁻¹ x⟩ := by
      rintro ⟨t | i, a⟩ hf x hx
      · exact hl t x
      obtain ⟨k, rfl⟩ := exists_castSucc (hf rfl)
      dsimp only at hx
      have hm : (⟨(k.castSucc : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k :=
        Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
      simp only [move23Face, hm]
      split_ifs with hi
      · subst hi
        refine hr 0 k x _ (funext fun j => ?_)
        rw [bipyramidPoint_oldCorner, bipyramidPoint_newCorner]
        rcases eq_or_ne j k with rfl | hjk <;> simp [*]
      · obtain rfl : i = 1 := by omega
        refine hr 1 k x _ (funext fun j => ?_)
        rw [bipyramidPoint_oldCorner, bipyramidPoint_newCorner]
        rcases eq_or_ne j k with rfl | hjk <;>
          simp [castSucc_ne_three, swap_apply_of_ne_of_ne, *]
    have hρ : ((move23Face (K.partner f)).2 * K.vertexMap f * (move23Face f).2⁻¹)
        (move23Face f).1.2 = (move23Face (K.partner f)).1.2 := by
      rw [← move23Face_snd f hf, ← move23Face_snd _ hK, ← K.vertexMap_self]
      simp
    have := partner_eq_of_mk_eq (G := L) (t := (move23Face f).1.1) (a := (move23Face f).1.2)
      (t' := (move23Face (K.partner f)).1.1)
      (ρ := (move23Face (K.partner f)).2 * K.vertexMap f * (move23Face f).2⁻¹)
      (hρ ▸ move23Face_ne hK hf (K.partner_ne f)) fun y hy => by
        have hy' : relabelPoint (move23Face f).2 y f.2 = 0 := by
          rw [← move23Face_snd f hf] at hy
          exact hy
        have hy'' : relabelPoint (K.vertexMap f)⁻¹ (relabelPoint (move23Face f).2 y)
            (K.partner f).2 = 0 := by
          rw [← K.vertexMap_self]
          simpa using hy'
        have h2 := congrArg h (mk_eq_mk_partner K f _ hy')
        rw [key f hf _ hy', key _ hK _ hy''] at h2
        have e : relabelPoint (move23Face f).2⁻¹ (relabelPoint (move23Face f).2 y) = y := by
          ext c
          simp
        rw [e] at h2
        exact h2.trans (congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (by ext c; simp))
    rwa [hρ] at this

/-- The labels of the old tetrahedron `i` and the corners that are not the apex `i`. -/
noncomputable def oldLabel (i : Fin 2) : Fin 4 ≃ {p : Fin 2 ⊕ Fin 3 // p ≠ .inl i} :=
  .ofBijective (fun a => ⟨oldCorner i a, by revert i a; decide⟩) (by revert i; decide)

/-- The labels of the new tetrahedron `k` and the corners that are not the corner `k`. -/
noncomputable def newLabel (k : Fin 3) : Fin 4 ≃ {p : Fin 2 ⊕ Fin 3 // p ≠ .inr k} :=
  .ofBijective (fun a => ⟨newCorner k a, by revert k a; decide⟩) (by revert k; decide)

/-- The place of a point does not depend on the names of the corners. -/
theorem bipyramidPoint_relabelPoint (v : Fin 4 → Fin 2 ⊕ Fin 3) (π : Perm (Fin 4))
    (x : stdSimplex ℝ (Fin 4)) :
    bipyramidPoint v (relabelPoint π x) = bipyramidPoint (v ∘ π.symm) x :=
  (Finset.sum_congr rfl fun a _ => by simp).trans
    (Equiv.sum_comp π fun a => x a • bipyramidCorner (v (π.symm a)))

/-- A gluing with new names for the tetrahedra and their corners. -/
theorem exists_isIso_homeomorph {σ' : Type} (K : TetrahedralGluing σ) (g : σ' ≃ σ)
    (π : σ' → Perm (Fin 4)) : ∃ (K' : TetrahedralGluing σ') (φ : K'.space ≃ₜ K.space), K.IsIso K' ∧
      ∀ t x, φ (Quot.mk _ ⟨t, x⟩) = Quot.mk _ ⟨g t, relabelPoint (π t) x⟩ := by
  obtain ⟨φ, hφ, -⟩ := exists_homeomorph_of_relabel (K := K)
    (L := K.relabel g.symm fun u => π (g.symm u)) (e := g.symm) (π := fun u => π (g.symm u))
    fun f => by simp [relabel]
  refine ⟨_, φ.symm, K.isIso_relabel _ _, fun t x => φ.symm_apply_eq.2 ?_⟩
  rw [hφ]
  refine congrArg (Quot.mk _) (Sigma.ext (g.symm_apply_apply t).symm (heq_of_eq ?_))
  ext c
  simp

/-- **The 2–3 move in the glued space.**  One gluing arises from another by a 2–3 move exactly when
both triangulate one space and are the same up to one bipyramid: there the first gluing has two
different tetrahedra `s 0` and `s 1` that meet in the triangle between the apexes, the second has
three tetrahedra `t 0`, `t 1`, `t 2` around the edge that joins the apexes, each with two corners of
the triangle, and every other tetrahedron of the first gluing is one of the second. -/
theorem isTwoThreeMove_iff_exists_bipyramid {σ σ' : Type} {K : TetrahedralGluing σ}
    {L : TetrahedralGluing σ'} :
    K.IsTwoThreeMove L ↔ ∃ (h : K.space ≃ₜ L.space) (s : Fin 2 ↪ σ) (t : Fin 3 ↪ σ')
      (v : ∀ i, Fin 4 ≃ {p : Fin 2 ⊕ Fin 3 // p ≠ .inl i})
      (w : ∀ k, Fin 4 ≃ {p : Fin 2 ⊕ Fin 3 // p ≠ .inr k}),
      (∀ i k x y, bipyramidPoint (fun a => v i a) x = bipyramidPoint (fun a => w k a) y →
        h (Quot.mk _ ⟨s i, x⟩) = Quot.mk _ ⟨t k, y⟩) ∧
      ∀ u ∉ range s, ∃ u' ∉ range t, ∃ π, ∀ x,
        h (Quot.mk _ ⟨u, x⟩) = Quot.mk _ ⟨u', relabelPoint π x⟩ := by
  constructor
  · rintro ⟨τ, K₀, L₀, hm, ⟨e, π, hπ⟩, ⟨d, ρ, hρ⟩⟩
    obtain ⟨h, hl, hr⟩ := isMove23_iff_exists_homeomorph.1 hm
    obtain ⟨φ, hφ, -⟩ := exists_homeomorph_of_relabel hπ
    obtain ⟨ψ, hψ, -⟩ := exists_homeomorph_of_relabel hρ
    refine ⟨φ.trans (h.trans ψ.symm), Function.Embedding.inr.trans e.symm.toEmbedding,
      Function.Embedding.inr.trans d.symm.toEmbedding,
      fun i => (π (e.symm (.inr i))).trans (oldLabel i),
      fun k => (ρ (d.symm (.inr k))).trans (newLabel k), fun i k x y hxy => ?_, fun u hu => ?_⟩
    · refine ψ.symm_apply_eq.2 ?_
      change h (φ (Quot.mk _ ⟨e.symm (.inr i), x⟩)) = ψ (Quot.mk _ ⟨d.symm (.inr k), y⟩)
      rw [hφ, hψ]
      simp only [apply_symm_apply]
      exact hr i k _ _ (by rw [bipyramidPoint_relabelPoint, bipyramidPoint_relabelPoint]; exact hxy)
    · obtain ⟨z, hz⟩ : ∃ z, e u = .inl z := by
        rcases he : e u with z | i
        · exact ⟨z, rfl⟩
        · exact absurd ⟨i, e.symm_apply_eq.2 he.symm⟩ hu
      refine ⟨d.symm (.inl z), ?_, (π u)⁻¹ * ρ (d.symm (.inl z)), fun x => ψ.symm_apply_eq.2 ?_⟩
      · rintro ⟨k, hk⟩
        exact Sum.inr_ne_inl (d.symm.injective hk)
      · change h (φ _) = _
        rw [hφ, hψ]
        simp only [hz, hl, apply_symm_apply]
        exact congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (by ext c; simp)
  · rintro ⟨h, s, t, v, w, hb, ho⟩
    have : Nonempty σ' := ⟨t 0⟩
    choose! f hf π hπ using ho
    let μ i : Perm (Fin 4) := (v i).trans (oldLabel i).symm
    let ν k : Perm (Fin 4) := (w k).trans (newLabel k).symm
    have hb' : ∀ i k x y, bipyramidPoint (oldCorner i) x = bipyramidPoint (newCorner k) y →
        h (Quot.mk _ ⟨s i, relabelPoint (μ i) x⟩) = Quot.mk _ ⟨t k, relabelPoint (ν k) y⟩ := by
      intro i k x y hxy
      refine hb i k _ _ ?_
      rw [bipyramidPoint_relabelPoint, bipyramidPoint_relabelPoint]
      convert hxy using 2
      · exact funext fun a => by simp [μ]; rfl
      · exact funext fun a => by simp [ν]; rfl
    let b : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by positivity, by simp⟩
    have hb0 : ∀ c, b c ≠ 0 := fun _ => show (1 / 4 : ℝ) ≠ 0 by norm_num
    have hs : Function.Bijective (Sum.elim (Subtype.val : ↥(range s)ᶜ → σ) s) := by
      refine ⟨Subtype.val_injective.sumElim s.injective fun u i hi => u.2 ⟨i, hi.symm⟩, fun u => ?_⟩
      by_cases hu : u ∈ range s
      · exact ⟨.inr hu.choose, hu.choose_spec⟩
      · exact ⟨.inl ⟨u, hu⟩, rfl⟩
    have ht : Function.Bijective (Sum.elim (fun u : ↥(range s)ᶜ => f u) t) := by
      refine ⟨Function.Injective.sumElim (fun u u' huu => Subtype.ext ?_) t.injective
        fun u i hi => hf u u.2 ⟨i, hi.symm⟩, fun q => ?_⟩
      · have := (hπ u u.2 b).trans (((congrArg (fun q => Quot.mk _ (Sigma.mk q b)) huu)).trans
          (hπ u' u'.2 b).symm)
        exact congrArg Sigma.fst (eq_of_mk_eq_of_interior hb0 (h.injective this))
      · obtain ⟨⟨p, x⟩, hp⟩ := Quot.exists_rep (h.symm (Quot.mk _ ⟨q, b⟩))
        replace hp := (h.symm_apply_eq.1 hp.symm)
        by_cases hu : p ∈ range s
        · obtain ⟨i, rfl⟩ := hu
          obtain ⟨k, y, hy⟩ := exists_newCorner i (relabelPoint (μ i)⁻¹ x)
          have := hb' i k _ _ hy
          rw [show relabelPoint (μ i) (relabelPoint (μ i)⁻¹ x) = x by ext c; simp, ← hp] at this
          exact ⟨.inr k, (congrArg Sigma.fst (eq_of_mk_eq_of_interior hb0 this)).symm⟩
        · rw [hπ p hu] at hp
          exact ⟨.inl ⟨p, hu⟩, (congrArg Sigma.fst (eq_of_mk_eq_of_interior hb0 hp)).symm⟩
    obtain ⟨K', φ, hK, hφ⟩ := K.exists_isIso_homeomorph (.ofBijective _ hs) (Sum.elim 1 μ)
    obtain ⟨L', ψ, hL, hψ⟩ :=
      L.exists_isIso_homeomorph (.ofBijective _ ht) (Sum.elim (fun u => π u) ν)
    refine ⟨_, K', L', isMove23_iff_exists_homeomorph.2 ⟨φ.trans (h.trans ψ.symm), fun u x =>
      ψ.symm_apply_eq.2 ?_, fun i k x y hxy => ψ.symm_apply_eq.2 ?_⟩, hK, hL⟩
    · change h (φ _) = _
      rw [hφ, hψ]
      exact hπ u u.2 x
    · change h (φ _) = _
      rw [hφ, hψ]
      exact hb' i k x y hxy

end TetrahedralGluing
