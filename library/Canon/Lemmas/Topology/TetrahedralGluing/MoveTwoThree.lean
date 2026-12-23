/-
The homeomorphism of glued spaces given by a 2–3 move.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Iso
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.LocallyFinite

/-!
# A 2–3 move keeps the glued space

Two tetrahedra with a common face and three tetrahedra around an axis triangulate one bipyramid.
With the centroid of the common face put at the midpoint of the axis, both changes of barycentric
coordinates are piecewise affine, and give mutually inverse maps of the glued spaces which carry
vertices to vertices.
-/

open Equiv Set

namespace TetrahedralGluing

universe u

namespace Bipyramidal

/-- The point of one of the two tetrahedra that is the point `y` of the tetrahedron `k` of the
three around the axis. -/
noncomputable def oldPoint (k : Fin 3) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => if c = 3 then |y 3 - y k.castSucc|
      else (if c = k.castSucc then 0 else (y c)) + 2 / 3 * min (y 3) (y k.castSucc), by
    refine ⟨fun c => ?_, ?_⟩
    · have := y.2.1 c
      have := y.2.1 3
      have := y.2.1 k.castSucc
      have : 0 ≤ min (y 3) (y k.castSucc) := le_min (y.2.1 3) (y.2.1 _)
      dsimp only
      split_ifs <;> first | exact abs_nonneg _ | positivity
    · have h : y 0 + y 1 + y 2 + y 3 = 1 :=
        (Fin.sum_univ_four (y : Fin 4 → ℝ)).symm.trans y.2.2
      rcases le_total (y k.castSucc) (y 3) with hm | hm
      · rw [min_eq_right hm, abs_of_nonneg (sub_nonneg.2 hm), Fin.sum_univ_four]
        fin_cases k <;> simp at hm ⊢ <;> linarith
      · rw [min_eq_left hm, abs_of_nonpos (sub_nonpos.2 hm), Fin.sum_univ_four]
        fin_cases k <;> simp at hm ⊢ <;> linarith⟩

/-- The point of the tetrahedron `k` around the axis that is the point `x` of the tetrahedron
`i` of the two, when the coordinate `k` of `x` is least among those of the common vertices. -/
noncomputable def newPoint (i : Fin 2) (k : Fin 3) (x : stdSimplex ℝ (Fin 4))
    (hk : ∀ j : Fin 3, x k.castSucc ≤ x j.castSucc) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => if c = 3 then (if i = 0 then (x 3) else 0) + 3 / 2 * x k.castSucc
      else if c = k.castSucc then (if i = 0 then 0 else (x 3)) + 3 / 2 * x k.castSucc
      else (x c) - x k.castSucc, by
    refine ⟨fun c => ?_, ?_⟩
    · have := x.2.1 c
      have := x.2.1 3
      have := x.2.1 k.castSucc
      dsimp only
      split_ifs with h₁ h₂ h₃ h₄ <;> try positivity
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show c ≠ Fin.last 3 from h₁)
      exact sub_nonneg.2 (hk j)
    · have h : x 0 + x 1 + x 2 + x 3 = 1 :=
        (Fin.sum_univ_four (x : Fin 4 → ℝ)).symm.trans x.2.2
      rw [Fin.sum_univ_four]
      fin_cases k <;> fin_cases i <;> simp <;> linarith⟩

/-- The coordinates of a point in one of the two tetrahedra. -/
@[simp]
theorem oldPoint_apply (k : Fin 3) (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    (((oldPoint k y) : Fin 4 → ℝ) c) = if c = 3 then |y 3 - y k.castSucc|
      else (if c = k.castSucc then 0 else (y c)) + 2 / 3 * min (y 3) (y k.castSucc) :=
  rfl

/-- The coordinates of a point in one of the three tetrahedra. -/
@[simp]
theorem newPoint_apply (i : Fin 2) (k : Fin 3) (x : stdSimplex ℝ (Fin 4))
    (hk : ∀ j : Fin 3, x k.castSucc ≤ x j.castSucc) (c : Fin 4) :
    (((newPoint i k x hk) : Fin 4 → ℝ) c) =
      if c = 3 then (if i = 0 then (x 3) else 0) + 3 / 2 * x k.castSucc
      else if c = k.castSucc then (if i = 0 then 0 else (x 3)) + 3 / 2 * x k.castSucc
      else (x c) - (x k.castSucc) :=
  rfl

/-- The least coordinate of a point is attained at one of the common vertices. -/
theorem exists_least (x : stdSimplex ℝ (Fin 4)) :
    ∃ k : Fin 3, ∀ j : Fin 3, x k.castSucc ≤ (x j.castSucc) :=
  Finite.exists_min fun j : Fin 3 => (x j.castSucc)

end Bipyramidal

open Bipyramidal

variable {τ σ : Type u} (K : TetrahedralGluing (τ ⊕ Fin 2)) (L : TetrahedralGluing (τ ⊕ Fin 3))

/-- A function on the points of the tetrahedra respects a gluing when it does so on each face. -/
theorem apply_eq_of_glued {Z : Sort*} (G : TetrahedralGluing σ)
    (F : (Σ _ : σ, stdSimplex ℝ (Fin 4)) → Z)
    (hF : ∀ (f : σ × Fin 4) (x : stdSimplex ℝ (Fin 4)), x f.2 = 0 →
      F ⟨f.1, x⟩ = F ⟨(G.partner f).1, relabelPoint (G.vertexMap f)⁻¹ x⟩)
    {p q : Σ _ : σ, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) : F p = F q := by
  obtain ⟨a, ha, hq, hc⟩ := h
  obtain ⟨t, y⟩ := q
  obtain rfl : (G.partner (p.1, a)).1 = t := hq
  refine (hF (p.1, a) p.2 ha).trans (congrArg F (Sigma.ext rfl (heq_of_eq ?_)))
  ext c
  simpa using (hc ((G.vertexMap (p.1, a))⁻¹ c)).symm

/-- A point of a face and the corresponding point of the partner face have one image. -/
theorem mk_eq_mk_partner (G : TetrahedralGluing σ) (f : σ × Fin 4) (x : stdSimplex ℝ (Fin 4))
    (hx : x f.2 = 0) :
    (Quot.mk _ ⟨f.1, x⟩ : G.space) =
      Quot.mk _ ⟨(G.partner f).1, relabelPoint (G.vertexMap f)⁻¹ x⟩ :=
  Quot.sound ⟨f.2, hx, rfl, fun c => by simp⟩

/-- The map from the three tetrahedra to the space of the two, before passing to the quotient. -/
noncomputable def toTwo : (Σ _ : τ ⊕ Fin 3, stdSimplex ℝ (Fin 4)) → K.space
  | ⟨.inl t, y⟩ => Quot.mk _ ⟨.inl t, y⟩
  | ⟨.inr k, y⟩ => if (y k.castSucc) ≤ (y 3) then Quot.mk _ ⟨.inr 0, oldPoint k y⟩
      else Quot.mk _ ⟨.inr 1, oldPoint k y⟩

/-- The map from the two tetrahedra to the space of the three, before passing to the quotient. -/
noncomputable def toThree : (Σ _ : τ ⊕ Fin 2, stdSimplex ℝ (Fin 4)) → L.space
  | ⟨.inl t, x⟩ => Quot.mk _ ⟨.inl t, x⟩
  | ⟨.inr i, x⟩ =>
      Quot.mk _ ⟨.inr (exists_least x).choose,
        newPoint i (exists_least x).choose x (exists_least x).choose_spec⟩

variable {K L}

/-- Two points with the same coordinates are one point. -/
theorem ext_coord {x y : stdSimplex ℝ (Fin 4)} (h : ∀ j : Fin 3, x j.castSucc = y j.castSucc)
    (h' : x 3 = y 3) : x = y :=
  Subtype.ext (funext fun c => Fin.lastCases h' h c)

/-- The vertex label of a common vertex is not `3`. -/
theorem castSucc_ne_three (k : Fin 3) : k.castSucc ≠ 3 :=
  Fin.castSucc_ne_last k

/-- A common vertex label among the four. -/
theorem exists_castSucc {c : Fin 4} (hc : c ≠ 3) : ∃ k : Fin 3, k.castSucc = c :=
  Fin.exists_castSucc_eq.2 hc

section Move

variable (h : IsMove23 K L)

include h in
/-- On the common face the two old tetrahedra agree. -/
theorem mk_common_face (x : stdSimplex ℝ (Fin 4)) (hx : x 3 = 0) :
    (Quot.mk _ ⟨.inr 0, x⟩ : K.space) = Quot.mk _ ⟨.inr 1, x⟩ := by
  rw [mk_eq_mk_partner K (.inr 0, 3) x hx, h.1, h.2.1]
  exact congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => by simp) (by simp))

include h in
/-- The image in the new space does not depend on the least coordinate that is chosen. -/
theorem toThree_eq (i : Fin 2) (k : Fin 3) (x : stdSimplex ℝ (Fin 4))
    (hk : ∀ j : Fin 3, x k.castSucc ≤ x j.castSucc) :
    toThree L ⟨.inr i, x⟩ = Quot.mk _ ⟨.inr k, newPoint i k x hk⟩ := by
  have key : ∀ (k l : Fin 3) (hk : ∀ j : Fin 3, x k.castSucc ≤ x j.castSucc)
      (hl : ∀ j : Fin 3, x l.castSucc ≤ x j.castSucc),
      (Quot.mk _ ⟨.inr k, newPoint i k x hk⟩ : L.space) =
        Quot.mk _ ⟨.inr l, newPoint i l x hl⟩ := by
    intro k l hk hl
    rcases eq_or_ne k l with rfl | hkl
    · rfl
    have he : x k.castSucc = (x l.castSucc) := le_antisymm (hk l) (hl k)
    rw [mk_eq_mk_partner L (.inr k, l.castSucc) (newPoint i k x hk)
      (by simp [castSucc_ne_three, hkl.symm, he]), (h.2.2.1 k l hkl).1,
      (h.2.2.1 k l hkl).2]
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
    · rcases eq_or_ne j k with rfl | hjk
      · simp [castSucc_ne_three, hkl, hkl.symm, he]
      rcases eq_or_ne j l with rfl | hjl
      · simp [castSucc_ne_three, he]
      simp [castSucc_ne_three, hjk, hjl, swap_apply_of_ne_of_ne, he]
    · simp [swap_apply_of_ne_of_ne, (castSucc_ne_three k).symm,
        (castSucc_ne_three l).symm, he]
  exact key _ k _ hk

/-- An outer face of the two tetrahedra, or a face elsewhere, becomes a face after the move with
its vertices relabelled. -/
theorem move23Face_snd (f : (τ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3) :
    (move23Face f).2 f.2 = (move23Face f).1.2 := by
  obtain ⟨t | i, a⟩ := f
  · rfl
  · obtain ⟨k, rfl⟩ := exists_castSucc (hf rfl)
    fin_cases i <;> simp [move23Face]

/-- The map to the two tetrahedra on an outer face. -/
theorem toTwo_move23Face (h : IsMove23 K L) (f : (τ ⊕ Fin 2) × Fin 4)
    (hf : f.1.isRight → f.2 ≠ 3) (x : stdSimplex ℝ (Fin 4)) (hx : x f.2 = 0) :
    toTwo K ⟨(move23Face f).1.1, relabelPoint (move23Face f).2⁻¹ x⟩ = Quot.mk _ ⟨f.1, x⟩ := by
  obtain ⟨t | i, a⟩ := f
  · exact congrArg (fun z => Quot.mk _ (Sigma.mk _ z))
      (ext_coord (fun j => by simp [move23Face]) (by simp [move23Face]))
  obtain ⟨k, rfl⟩ := exists_castSucc (hf rfl)
  dsimp only at hx
  have hm : (⟨(k.castSucc : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k :=
    Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
  fin_cases i
  · simp only [move23Face, if_true, hm, Fin.zero_eta, toTwo]
    rw [if_pos (by simp [hx])]
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
    · rcases eq_or_ne j k with rfl | hjk
      · simp [castSucc_ne_three, hx]
      · simp [castSucc_ne_three, hjk, hx]
    · simp [hx]
  · simp only [move23Face, Fin.mk_one, one_ne_zero, if_false, hm, toTwo]
    have hp : oldPoint k (relabelPoint (swap k.castSucc 3)⁻¹ x) = x := by
      refine ext_coord (fun j => ?_) ?_
      · rcases eq_or_ne j k with rfl | hjk
        · simp [castSucc_ne_three, hx]
        · simp [castSucc_ne_three, hjk, swap_apply_of_ne_of_ne, hx]
      · simp [hx]
    rw [hp]
    split_ifs with h0
    · exact mk_common_face h x (le_antisymm (by simpa [hx] using h0) (x.2.1 3))
    · rfl

include h in
/-- The map to the three tetrahedra on an outer face. -/
theorem toThree_move23Face (f : (τ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3)
    (x : stdSimplex ℝ (Fin 4)) (hx : x f.2 = 0) :
    toThree L ⟨f.1, x⟩ = Quot.mk _ ⟨(move23Face f).1.1, relabelPoint (move23Face f).2⁻¹ x⟩ := by
  obtain ⟨t | i, a⟩ := f
  · exact congrArg (fun z => Quot.mk _ (Sigma.mk _ z))
      (ext_coord (fun j => by simp [move23Face]) (by simp [move23Face]))
  obtain ⟨k, rfl⟩ := exists_castSucc (hf rfl)
  dsimp only at hx
  have hm : (⟨(k.castSucc : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k :=
    Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
  rw [toThree_eq h i k x fun j => by rw [hx]; exact x.2.1 _]
  fin_cases i
  · simp only [move23Face, if_true, hm, Fin.zero_eta]
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
    · rcases eq_or_ne j k with rfl | hjk
      · simp [castSucc_ne_three, hx]
      · simp [castSucc_ne_three, hjk, hx]
    · simp [hx]
  · simp only [move23Face, Fin.mk_one, one_ne_zero, if_false, hm]
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
    · rcases eq_or_ne j k with rfl | hjk
      · simp [castSucc_ne_three, hx]
      · simp [castSucc_ne_three, hjk, swap_apply_of_ne_of_ne, hx]
    · simp [hx]

include h in
/-- The partner of a face away from the common face is away from it too. -/
theorem partner_outer (f : (τ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3) :
    (K.partner f).1.isRight → (K.partner f).2 ≠ 3 := by
  intro hr ha
  obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
  have h1 : K.partner (.inr 1, 3) = (.inr 0, 3) := by
    rw [← h.1, K.partner_partner]
  have hp : f = K.partner (.inr i, 3) := by
    rw [← hi, ← ha, Prod.mk.eta, K.partner_partner]
  fin_cases i
  · rw [show f = (.inr 1, 3) from hp.trans h.1] at hf
    exact hf rfl rfl
  · rw [show f = (.inr 0, 3) from hp.trans h1] at hf
    exact hf rfl rfl

include h in
/-- The map to the two tetrahedra respects the gluing. -/
theorem toTwo_respects {p q : Σ _ : τ ⊕ Fin 3, stdSimplex ℝ (Fin 4)} (hpq : L.Glued p q) :
    toTwo K p = toTwo K q := by
  refine apply_eq_of_glued L (toTwo K) (fun f x hx => ?_) hpq
  have outer : ∀ g : (τ ⊕ Fin 2) × Fin 4, (g.1.isRight → g.2 ≠ 3) → (move23Face g).1 = f →
      toTwo K ⟨f.1, x⟩ = toTwo K ⟨(L.partner f).1, relabelPoint (L.vertexMap f)⁻¹ x⟩ := by
    rintro g hg rfl
    obtain ⟨hp, hv⟩ := h.2.2.2 g hg
    set y := relabelPoint (move23Face g).2 x with hy
    have hy0 : y g.2 = 0 := by
      rw [hy, relabelPoint_apply, move23Face_snd g hg, hx]
    have hxy : x = relabelPoint (move23Face g).2⁻¹ y := by
      ext c; simp [hy]
    have hz : (((relabelPoint (K.vertexMap g)⁻¹ y) : Fin 4 → ℝ) ((K.partner g).2)) = 0 := by
      rw [relabelPoint_apply, ← K.vertexMap_self g, Perm.inv_def, symm_apply_apply, hy0]
    rw [hp, hv]
    conv_lhs => rw [hxy, toTwo_move23Face h g hg y hy0, mk_eq_mk_partner K g y hy0]
    rw [← toTwo_move23Face h _ (partner_outer h g hg) _ hz]
    refine congrArg (fun z => toTwo K (Sigma.mk _ z)) ?_
    ext c
    simp [hy]
  obtain ⟨t | k, a⟩ := f
  · exact outer (.inl t, a) nofun rfl
  rcases eq_or_ne a 3 with rfl | ha
  · refine outer (.inr 1, k.castSucc) (fun _ => castSucc_ne_three k) ?_
    simp [move23Face, Nat.mod_eq_of_lt k.isLt]
  obtain ⟨l, rfl⟩ := exists_castSucc ha
  rcases eq_or_ne k l with rfl | hkl
  · refine outer (.inr 0, k.castSucc) (fun _ => castSucc_ne_three k) ?_
    simp [move23Face, Nat.mod_eq_of_lt k.isLt]
  rw [(h.2.2.1 k l hkl).1, (h.2.2.1 k l hkl).2]
  dsimp only at hx
  have hp : oldPoint k x = oldPoint l (relabelPoint (swap k.castSucc l.castSucc)⁻¹ x) := by
    refine ext_coord (fun j => ?_) ?_
    · rcases eq_or_ne j k with rfl | hjk
      · simp [castSucc_ne_three, hkl, hx, swap_apply_of_ne_of_ne,
          (castSucc_ne_three j).symm, (castSucc_ne_three l).symm]
      rcases eq_or_ne j l with rfl | hjl
      · simp [castSucc_ne_three, hjk, hx, swap_apply_of_ne_of_ne,
          (castSucc_ne_three j).symm, (castSucc_ne_three k).symm]
      simp [castSucc_ne_three, hjk, hjl, swap_apply_of_ne_of_ne,
        (castSucc_ne_three l).symm, (castSucc_ne_three k).symm]
    · simp [swap_apply_of_ne_of_ne, (castSucc_ne_three l).symm,
        (castSucc_ne_three k).symm]
  simp [toTwo, hp, swap_apply_of_ne_of_ne, (castSucc_ne_three l).symm, (castSucc_ne_three k).symm]

include h in
/-- The map to the three tetrahedra respects the gluing. -/
theorem toThree_respects {p q : Σ _ : τ ⊕ Fin 2, stdSimplex ℝ (Fin 4)} (hpq : K.Glued p q) :
    toThree L p = toThree L q := by
  refine apply_eq_of_glued K (toThree L) (fun f x hx => ?_) hpq
  by_cases hf : f.1.isRight → f.2 ≠ 3
  · obtain ⟨hp, hv⟩ := h.2.2.2 f hf
    have hz : (((relabelPoint (K.vertexMap f)⁻¹ x) : Fin 4 → ℝ) ((K.partner f).2)) = 0 := by
      change ((x : Fin 4 → ℝ) ((K.vertexMap f)⁻¹ (K.partner f).2)) = 0
      rw [← K.vertexMap_self f, Perm.inv_def, symm_apply_apply, hx]
    rw [toThree_move23Face h f hf x hx, toThree_move23Face h _ (partner_outer h f hf) _ hz,
      mk_eq_mk_partner L (move23Face f).1 (relabelPoint (move23Face f).2⁻¹ x)
        (by
          change ((x : Fin 4 → ℝ) ((move23Face f).2⁻¹ (move23Face f).1.2)) = 0
          rw [← move23Face_snd f hf, Perm.inv_def, symm_apply_apply, hx]),
      hp, hv]
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) ?_
    ext c
    simp
  · push Not at hf
    obtain ⟨hr, ha⟩ := hf
    obtain ⟨t, a⟩ := f
    obtain ⟨i, rfl⟩ := Sum.isRight_iff.1 hr
    subst ha
    dsimp only at hx
    have h1 : K.partner (.inr 1, 3) = (.inr 0, 3) := by
      rw [← h.1, K.partner_partner]
    have h1v : K.vertexMap (.inr 1, 3) = 1 := by
      rw [← h.1, K.vertexMap_partner, h.2.1, inv_one]
    obtain ⟨k, hk⟩ := exists_least x
    fin_cases i
    · simp only [Fin.zero_eta, h.1, h.2.1, inv_one]
      rw [show relabelPoint 1 x = x from Subtype.ext rfl, toThree_eq h 0 k x hk,
        toThree_eq h 1 k x hk]
      refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) ?_
      ext c
      simp [hx]
    · simp only [Fin.mk_one, h1, h1v, inv_one]
      rw [show relabelPoint 1 x = x from Subtype.ext rfl, toThree_eq h 0 k x hk,
        toThree_eq h 1 k x hk]
      refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) ?_
      ext c
      simp [hx]

include h in
/-- The map to the two tetrahedra is continuous. -/
theorem continuous_toTwo : Continuous (toTwo K : (Σ _ : τ ⊕ Fin 3, stdSimplex ℝ (Fin 4)) → _) := by
  refine continuous_sigma ?_
  rintro (t | k)
  · exact continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : τ ⊕ Fin 2 => stdSimplex ℝ (Fin 4)) (i := .inl t))
  have hc : ∀ c : Fin 4, Continuous fun y : stdSimplex ℝ (Fin 4) => (y c) := fun c =>
    (continuous_apply c).comp continuous_subtype_val
  have ho : Continuous (oldPoint k) := by
    refine (continuous_pi fun c => ?_ : Continuous fun (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) =>
      if c = 3 then |y 3 - y k.castSucc|
      else (if c = k.castSucc then 0 else (y c)) +
        2 / 3 * min (y 3) (y k.castSucc)).subtype_mk _
    split_ifs
    · exact ((hc 3).sub (hc _)).abs
    · exact continuous_const.add (continuous_const.mul ((hc 3).min (hc _)))
    · exact (hc c).add (continuous_const.mul ((hc 3).min (hc _)))
  have hi : ∀ i : Fin 2, Continuous fun y =>
      (Quot.mk _ ⟨.inr i, oldPoint k y⟩ : K.space) := fun i => continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun _ : τ ⊕ Fin 2 => stdSimplex ℝ (Fin 4)) (i := .inr i)).comp ho)
  exact Continuous.if_le (hi 0) (hi 1) (hc _) (hc _)
    fun y hy => mk_common_face h _ (by simp [hy])

include h in
/-- The map to the three tetrahedra is continuous. -/
theorem continuous_toThree :
    Continuous (toThree L : (Σ _ : τ ⊕ Fin 2, stdSimplex ℝ (Fin 4)) → _) := by
  refine continuous_sigma ?_
  rintro (t | i)
  · exact continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : τ ⊕ Fin 3 => stdSimplex ℝ (Fin 4)) (i := .inl t))
  have hc : ∀ c : Fin 4, Continuous fun y : stdSimplex ℝ (Fin 4) => (y c) := fun c =>
    (continuous_apply c).comp continuous_subtype_val
  let C : Fin 3 → Set (stdSimplex ℝ (Fin 4)) :=
    fun k => {x | ∀ j : Fin 3, x k.castSucc ≤ (x j.castSucc)}
  have hcl : ∀ k, IsClosed (C k) := fun k => by
    simp only [C, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (hc _) (hc _)
  refine (locallyFinite_of_finite C).continuous
    (iUnion_eq_univ_iff.2 fun x => exists_least x) hcl fun k => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hn : Continuous fun x : C k => newPoint i k x.1 x.2 := by
    refine (continuous_pi fun c => ?_ : Continuous fun (x : C k) (c : Fin 4) =>
      if c = 3 then (if i = 0 then (x.1 3) else 0) + 3 / 2 * x.1 k.castSucc
      else if c = k.castSucc then (if i = 0 then 0 else (x.1 3)) + 3 / 2 * x.1 k.castSucc
      else (x.1 c) - x.1 k.castSucc).subtype_mk _
    have hc' : ∀ c : Fin 4, Continuous fun x : C k => (x.1 c) := fun c =>
      (hc c).comp continuous_subtype_val
    split_ifs
    · exact (hc' 3).add (continuous_const.mul (hc' _))
    · exact continuous_const.add (continuous_const.mul (hc' _))
    · exact continuous_const.add (continuous_const.mul (hc' _))
    · exact (hc' 3).add (continuous_const.mul (hc' _))
    · exact (hc' c).sub (hc' _)
  refine (continuous_quot_mk.comp ((continuous_sigmaMk
    (σ := fun _ : τ ⊕ Fin 3 => stdSimplex ℝ (Fin 4)) (i := .inr k)).comp hn)).congr fun x => ?_
  exact (toThree_eq h i k x.1 x.2).symm

include h in
/-- The map to the two tetrahedra undoes the map to the three. -/
theorem toTwo_toThree (p : Σ _ : τ ⊕ Fin 2, stdSimplex ℝ (Fin 4)) :
    Quot.lift (toTwo K) (fun _ _ => toTwo_respects h) (toThree L p) = Quot.mk _ p := by
  obtain ⟨t | i, x⟩ := p
  · rfl
  obtain ⟨k, hk⟩ := exists_least x
  change Quot.lift (toTwo K) (fun _ _ => toTwo_respects h) (toThree L ⟨.inr i, x⟩) = _
  rw [toThree_eq h i k x hk]
  have h3 : 0 ≤ (x 3) := x.2.1 3
  have hp : oldPoint k (newPoint i k x hk) = x := by
    refine ext_coord (fun j => ?_) ?_
    · rcases eq_or_ne j k with rfl | hjk
      · fin_cases i <;> simp [castSucc_ne_three, h3] <;> ring
      · fin_cases i <;> simp [castSucc_ne_three, hjk, h3] <;> ring
    · fin_cases i <;> simp [castSucc_ne_three, abs_of_nonneg h3]
  change ite _ _ _ = _
  rw [hp]
  fin_cases i
  · rw [if_pos (by simp [castSucc_ne_three, h3])]
    rfl
  · split_ifs with hy
    · exact mk_common_face h x
        (le_antisymm (by simpa [castSucc_ne_three] using hy) h3)
    · rfl

include h in
/-- A 2–3 move gives a homeomorphism of the glued spaces which is the map to the two tetrahedra
and carries the vertices exactly onto the vertices. -/
theorem IsMove23.exists_homeomorph_toTwo :
    ∃ φ : L.space ≃ₜ K.space, (∀ p, φ (Quot.mk _ p) = toTwo K p) ∧
      φ '' Set.range (fun x : (τ ⊕ Fin 3) × Fin 4 => L.vertex x.1 x.2) =
        Set.range (fun x : (τ ⊕ Fin 2) × Fin 4 => K.vertex x.1 x.2) := by
  let φ : L.space → K.space := Quot.lift (toTwo K) fun p q => toTwo_respects h
  let ψ : K.space → L.space := Quot.lift (toThree L) fun p q => toThree_respects h
  have hψφ : ∀ z, ψ (φ z) = z := by
    intro z
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨t | k, y⟩ := p
      · rfl
      have hk : ∀ j : Fin 3, oldPoint k y k.castSucc ≤ oldPoint k y j.castSucc :=
          fun j => by
        rcases eq_or_ne j k with rfl | hjk
        · exact le_rfl
        · simp [castSucc_ne_three, hjk]
      change ψ (ite _ _ _) = _
      split_ifs with hy
      · change toThree L _ = _
        rw [toThree_eq h 0 k _ hk]
        refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
        · rcases eq_or_ne j k with rfl | hjk
          · simp [castSucc_ne_three, min_eq_right hy]
            ring
          · simp [castSucc_ne_three, hjk]
        · simp [castSucc_ne_three, min_eq_right hy,
            abs_of_nonneg (sub_nonneg.2 hy)]
          ring
      · change toThree L _ = _
        replace hy := (not_le.1 hy).le
        rw [toThree_eq h 1 k _ hk]
        refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
        · rcases eq_or_ne j k with rfl | hjk
          · simp [castSucc_ne_three, min_eq_left hy,
              abs_of_nonpos (sub_nonpos.2 hy)]
            ring
          · simp [castSucc_ne_three, hjk]
        · simp [castSucc_ne_three, min_eq_left hy]
          ring
  have hφψ : ∀ z, φ (ψ z) = z := by
    intro z
    induction z using Quot.ind with
    | mk p => exact toTwo_toThree h p
  refine ⟨⟨⟨φ, ψ, hψφ, hφψ⟩, continuous_quot_lift _ (continuous_toTwo h),
    continuous_quot_lift _ (continuous_toThree h)⟩, fun _ => rfl, ?_⟩
  have hto : ∀ x : (τ ⊕ Fin 3) × Fin 4,
      φ (L.vertex x.1 x.2) ∈ Set.range fun x : (τ ⊕ Fin 2) × Fin 4 => K.vertex x.1 x.2 := by
    rintro ⟨t | k, a⟩
    · exact ⟨(.inl t, a), rfl⟩
    change ite _ _ _ ∈ _
    rcases eq_or_ne a k.castSucc with rfl | hak
    · refine ⟨(.inr 1, 3), ?_⟩
      rw [if_neg (by simp [(castSucc_ne_three k).symm])]
      refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
      · rcases eq_or_ne j k with rfl | hjk
        · simp [castSucc_ne_three, (castSucc_ne_three j).symm]
        · simp [castSucc_ne_three, hjk, (castSucc_ne_three k).symm]
      · simp [(castSucc_ne_three k).symm]
    · refine ⟨(.inr 0, a), ?_⟩
      rw [if_pos (by simp [Pi.single_apply, Ne.symm hak]; split_ifs <;> norm_num)]
      refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
      · rcases eq_or_ne j k with rfl | hjk
        · simp [castSucc_ne_three, Pi.single_apply, Ne.symm hak]
          split_ifs <;> norm_num
        · simp [castSucc_ne_three, Pi.single_apply, hjk, Ne.symm hak]
          split_ifs <;> norm_num
      · simp [Pi.single_apply, Ne.symm hak]
        split_ifs <;> norm_num
  have hfrom : ∀ x : (τ ⊕ Fin 2) × Fin 4,
      ψ (K.vertex x.1 x.2) ∈ Set.range fun x : (τ ⊕ Fin 3) × Fin 4 => L.vertex x.1 x.2 := by
    rintro ⟨t | i, a⟩
    · exact ⟨(.inl t, a), rfl⟩
    obtain ⟨k, hka⟩ : ∃ k : Fin 3, k.castSucc ≠ a := by revert a; decide
    have hk : ∀ j : Fin 3, (((⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ :
        stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) k.castSucc) ≤ (Pi.single a 1 : Fin 4 → ℝ) j.castSucc :=
          fun j => by
      simp [Pi.single_apply, hka]
      split_ifs <;> norm_num
    change toThree L _ ∈ _
    rw [toThree_eq h i k _ hk]
    refine ⟨(.inr k, if a = 3 ∧ i = 1 then k.castSucc else a), ?_⟩
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (ext_coord (fun j => ?_) ?_)
    · rcases eq_or_ne j k with rfl | hjk
      · fin_cases i <;> rcases eq_or_ne a 3 with rfl | ha <;>
          simp [castSucc_ne_three, *]
      · fin_cases i <;> rcases eq_or_ne a 3 with rfl | ha <;>
          simp [castSucc_ne_three, Pi.single_apply, *]
    · fin_cases i <;> rcases eq_or_ne a 3 with rfl | ha <;>
        simp [(castSucc_ne_three k).symm,
          Ne.symm, *]
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact hto x
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hfrom x
    exact ⟨L.vertex y.1 y.2, ⟨y, rfl⟩, (congrArg φ hy).trans (hφψ (K.vertex x.1 x.2))⟩

include h in
/-- A 2–3 move gives a homeomorphism of the glued spaces which carries the vertices exactly onto
the vertices. -/
theorem IsMove23.exists_homeomorph :
    ∃ φ : L.space ≃ₜ K.space,
      φ '' Set.range (fun x : (τ ⊕ Fin 3) × Fin 4 => L.vertex x.1 x.2) =
        Set.range (fun x : (τ ⊕ Fin 2) × Fin 4 => K.vertex x.1 x.2) :=
  let ⟨φ, _, hφ⟩ := h.exists_homeomorph_toTwo
  ⟨φ, hφ⟩

end Move

end TetrahedralGluing
