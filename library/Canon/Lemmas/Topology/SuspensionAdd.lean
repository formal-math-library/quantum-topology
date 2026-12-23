/-
The sum of two pointed maps, a pointed map of the reduced suspensions.
-/
import Canon.Lemmas.Topology.FormalSuspensionCategory

/-!
# The sum of two pointed maps on the reduced suspensions

For pointed maps `a b : X ⟶ Y`, the sum of `a` and `b` is the pointed map `Σ X ⟶ Σ Y` of the
reduced suspensions which runs through the suspension of `a` on the first half of the
suspension coordinate and through the suspension of `b` on the second half: the point `[x, t]`
goes to `[a x, 2 t]` for `t ≤ 1/2` and to `[b x, 2 t - 1]` for `t ≥ 1/2`.

## Main results

* `PointedTopCat.homotopic_id_of_reparametrization`: a map `[x, t] ↦ [x, ψ t]` of a reduced
  suspension to itself, with `ψ 0 = 0` and `ψ 1 = 1`, is homotopic to the identity through
  pointed maps.
* `PointedTopCat.suspensionAdd a b`: the sum of two pointed maps.
* `PointedTopCat.suspensionAdd_comp`: the sum is natural in the target.
* `PointedTopCat.homotopic_suspensionAdd_constHom`,
  `PointedTopCat.homotopic_constHom_suspensionAdd`: the sum of a pointed map and the constant
  map is homotopic to the suspension of the pointed map.
* `Topology.FormalSuspension.StableMap.of_suspensionAdd_comp_of`,
  `Topology.FormalSuspension.StableMap.of_suspensionAdd_constHom`,
  `Topology.FormalSuspension.StableMap.of_constHom_suspensionAdd`: the stable maps of sums.
-/

universe u

open unitInterval CategoryTheory

namespace PointedTopCat

variable {X Y Z : PointedTopCat.{u}}

/-- The class of a point of the collapsed set is the base point of the reduced suspension. -/
theorem suspension_mk_eq_pt {p : X.right × I} (hp : SuspensionCollapsed X.pt p) :
    (Quot.mk _ p : (suspension.obj X).right) = (suspension.obj X).pt :=
  (suspension_mk_eq_pt_iff X p).2 hp

/-- **Reparametrization.**  A map `[x, t] ↦ [x, ψ t]` of a reduced suspension to itself, where
`ψ` is a continuous map of `[0, 1]` to itself with `ψ 0 = 0` and `ψ 1 = 1`, is homotopic to the
identity through pointed maps. -/
theorem homotopic_id_of_reparametrization (ψ : C(I, I)) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1)
    (r : suspension.obj X ⟶ suspension.obj X)
    (hr : ∀ (x : X.right) (t : I), r.right.hom (Quot.mk _ (x, t)) = Quot.mk _ (x, ψ t)) :
    homotopic r (𝟙 (suspension.obj X)) := by
  let G : C(I × (X.right × I), X.right × I) :=
    ⟨fun z => (z.2.1, Set.projIcc (0 : ℝ) 1 zero_le_one
      ((1 - (z.1 : ℝ)) * (ψ z.2.2 : ℝ) + (z.1 : ℝ) * (z.2.2 : ℝ))), by fun_prop⟩
  have hG : ∀ (s : I) (p : X.right × I), SuspensionCollapsed X.pt p →
      SuspensionCollapsed X.pt (G (s, p)) := by
    rintro s ⟨x, t⟩ (h | h | h)
    · exact Or.inl h
    · refine Or.inr (Or.inl (Subtype.ext ?_))
      have ht : t = 0 := h
      simp [G, ht, h0]
    · refine Or.inr (Or.inr (Subtype.ext ?_))
      have ht : t = 1 := h
      simp [G, ht, h1]
  obtain ⟨K, hK⟩ := exists_suspension_lift X X G hG
  refine ContinuousMap.homotopicOfPairs_of_map K ?_ ?_ ?_
  · intro z
    induction z using Quot.ind with | mk p => ?_
    obtain ⟨x, t⟩ := p
    rw [hK, hr]
    refine congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext ?_))
    simp [G]
  · intro z
    induction z using Quot.ind with | mk p => ?_
    obtain ⟨x, t⟩ := p
    rw [hK]
    refine congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext ?_))
    simp [G]
  · intro s z hz
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz]
    exact (hK s (X.pt, 0)).trans (suspension_mk_eq_pt (hG s _ (Or.inl rfl)))

/-- The sum of two pointed maps `a b : X ⟶ Y` on the points of `X × [0, 1]`: the point
`(x, t)` goes to `[a x, 2 t]` for `t ≤ 1/2` and to `[b x, 2 t - 1]` for `t ≥ 1/2`. -/
noncomputable def suspensionAddFun (a b : X ⟶ Y) (p : X.right × I) : (suspension.obj Y).right :=
  if (p.2 : ℝ) ≤ 1 / 2 then
    Quot.mk _ (a.right.hom p.1, Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.2))
  else Quot.mk _ (b.right.hom p.1, Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.2 - 1))

/-- For `t ≤ 1/2` the sum of two pointed maps `a` and `b` sends the point `(x, t)` to `[a x, 2 t]`.
-/
theorem suspensionAddFun_of_le (a b : X ⟶ Y) {p : X.right × I} (h : (p.2 : ℝ) ≤ 1 / 2) :
    suspensionAddFun a b p =
      Quot.mk _ (a.right.hom p.1, Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.2)) :=
  if_pos h

/-- For `t > 1/2` the sum of the pointed maps `a` and `b` sends `(x, t)` to `[b x, 2 t - 1]`. -/
theorem suspensionAddFun_of_not_le (a b : X ⟶ Y) {p : X.right × I} (h : ¬ (p.2 : ℝ) ≤ 1 / 2) :
    suspensionAddFun a b p =
      Quot.mk _ (b.right.hom p.1, Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.2 - 1)) :=
  if_neg h

/-- The sum of two pointed maps is continuous on `X × [0, 1]`. -/
theorem continuous_suspensionAddFun (a b : X ⟶ Y) : Continuous (suspensionAddFun a b) := by
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  · exact continuous_quot_mk.comp ((a.right.hom.continuous.comp continuous_fst).prodMk
      (continuous_projIcc.comp (by fun_prop)))
  · exact continuous_quot_mk.comp ((b.right.hom.continuous.comp continuous_fst).prodMk
      (continuous_projIcc.comp (by fun_prop)))
  · intro p hp
    have hp' : (p.2 : ℝ) = 1 / 2 := hp
    refine Quot.sound ⟨Or.inr (Or.inr (Subtype.ext ?_)), Or.inr (Or.inl (Subtype.ext ?_))⟩
    · simp [hp']
    · simp [hp']

/-- The sum of two pointed maps sends the collapsed set to the base point. -/
theorem suspensionAddFun_eq_pt (a b : X ⟶ Y) {p : X.right × I}
    (hp : SuspensionCollapsed X.pt p) : suspensionAddFun a b p = (suspension.obj Y).pt := by
  obtain ⟨x, t⟩ := p
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [suspensionAddFun_of_le a b h]
    refine suspension_mk_eq_pt ?_
    rcases hp with hp | hp | hp
    · exact Or.inl ((congrArg a.right.hom hp).trans (hom_pt a))
    · have ht : t = 0 := hp
      exact Or.inr (Or.inl (Subtype.ext (by simp [ht])))
    · have ht : t = 1 := hp
      rw [ht] at h
      norm_num at h
  · rw [suspensionAddFun_of_not_le a b h]
    refine suspension_mk_eq_pt ?_
    rcases hp with hp | hp | hp
    · exact Or.inl ((congrArg b.right.hom hp).trans (hom_pt b))
    · have ht : t = 0 := hp
      rw [ht] at h
      norm_num at h
    · have ht : t = 1 := hp
      exact Or.inr (Or.inr (Subtype.ext (by simp [ht]; norm_num)))

/-- **The sum of two pointed maps** `a b : X ⟶ Y`: the pointed map `Σ X ⟶ Σ Y` of the reduced
suspensions which sends `[x, t]` to `[a x, 2 t]` for `t ≤ 1/2` and to `[b x, 2 t - 1]` for
`t ≥ 1/2`. -/
noncomputable def suspensionAdd (a b : X ⟶ Y) : suspension.obj X ⟶ suspension.obj Y :=
  Under.homMk (TopCat.ofHom ⟨Quot.lift (suspensionAddFun a b) fun _ _ h =>
      (suspensionAddFun_eq_pt a b h.1).trans (suspensionAddFun_eq_pt a b h.2).symm,
    continuous_quot_lift _ (continuous_suspensionAddFun a b)⟩)
    (by ext ⟨⟩; exact suspensionAddFun_eq_pt a b (Or.inl rfl))

/-- The sum of two pointed maps, as a map of reduced suspensions, sends the class of a point `p` to
the value of the sum at `p`. -/
theorem suspensionAdd_mk (a b : X ⟶ Y) (p : X.right × I) :
    (suspensionAdd a b).right.hom (Quot.mk _ p) = suspensionAddFun a b p :=
  rfl

/-- The sum of two pointed maps is natural in the target. -/
theorem suspensionAdd_comp (a b : X ⟶ Y) (g : Y ⟶ Z) :
    suspensionAdd a b ≫ suspension.map g = suspensionAdd (a ≫ g) (b ≫ g) := by
  ext z
  induction z using Quot.ind with | mk p => ?_
  change (suspension.map g).right.hom (suspensionAddFun a b p) =
    suspensionAddFun (a ≫ g) (b ≫ g) p
  by_cases h : (p.2 : ℝ) ≤ 1 / 2
  · rw [suspensionAddFun_of_le a b h, suspensionAddFun_of_le _ _ h]
    rfl
  · rw [suspensionAddFun_of_not_le a b h, suspensionAddFun_of_not_le _ _ h]
    rfl

/-- The constant map followed by a pointed map is the constant map. -/
theorem constHom_comp (a : X ⟶ Y) : constHom Z X ≫ a = constHom Z Y := by
  ext z
  exact hom_pt a

/-- **Right unit.**  The sum of a pointed map `a` and the constant map is homotopic, through
pointed maps, to the reduced suspension of `a`. -/
theorem homotopic_suspensionAdd_constHom (a : X ⟶ Y) :
    homotopic (suspensionAdd a (constHom X Y)) (suspension.map a) := by
  have h1 : suspensionAdd a (constHom X Y) =
      suspensionAdd (𝟙 X) (constHom X X) ≫ suspension.map a := by
    rw [suspensionAdd_comp, Category.id_comp, constHom_comp]
  have h2 : homotopic (suspensionAdd (𝟙 X) (constHom X X)) (𝟙 (suspension.obj X)) := by
    refine homotopic_id_of_reparametrization
      ⟨fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t), by fun_prop⟩
      (Subtype.ext (by simp)) (Subtype.ext (by simp)) _ fun x t => ?_
    rw [suspensionAdd_mk]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [suspensionAddFun_of_le _ _ h]
      rfl
    · rw [suspensionAddFun_of_not_le _ _ h]
      refine (suspension_mk_eq_pt (Or.inl rfl)).trans (suspension_mk_eq_pt ?_).symm
      refine Or.inr (Or.inr (Subtype.ext ?_))
      have h' : (1 : ℝ) ≤ 2 * t := by linarith
      simp [Set.projIcc, h']
  rw [h1]
  have h3 := HomRel.comp_right (r := homotopic) (suspension.map a) h2
  rwa [Category.id_comp] at h3

/-- **Left unit.**  The sum of the constant map and a pointed map `b` is homotopic, through
pointed maps, to the reduced suspension of `b`. -/
theorem homotopic_constHom_suspensionAdd (b : X ⟶ Y) :
    homotopic (suspensionAdd (constHom X Y) b) (suspension.map b) := by
  have h1 : suspensionAdd (constHom X Y) b =
      suspensionAdd (constHom X X) (𝟙 X) ≫ suspension.map b := by
    rw [suspensionAdd_comp, Category.id_comp, constHom_comp]
  have h2 : homotopic (suspensionAdd (constHom X X) (𝟙 X)) (𝟙 (suspension.obj X)) := by
    refine homotopic_id_of_reparametrization
      ⟨fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1), by fun_prop⟩
      (Subtype.ext (by simp)) (Subtype.ext (by simp; norm_num)) _ fun x t => ?_
    rw [suspensionAdd_mk]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [suspensionAddFun_of_le _ _ h]
      refine (suspension_mk_eq_pt (Or.inl rfl)).trans (suspension_mk_eq_pt ?_).symm
      refine Or.inr (Or.inl (Subtype.ext ?_))
      have h' : 2 * (t : ℝ) - 1 ≤ 0 := by linarith
      simp [Set.projIcc, h']
    · rw [suspensionAddFun_of_not_le _ _ h]
      rfl
  rw [h1]
  have h3 := HomRel.comp_right (r := homotopic) (suspension.map b) h2
  rwa [Category.id_comp] at h3

end PointedTopCat

namespace Topology

namespace FormalSuspension

namespace StableMap

open PointedTopCat (suspension suspensionAdd constHom)

variable {X Y Z : PointedTopCat.{u}}

/-- The stable map of the sum of two pointed maps `a b : X ⟶ Y`, followed by the stable map of
a pointed map `g : Y ⟶ Z`, is the stable map of the sum of `a ≫ g` and `b ≫ g`. -/
theorem of_suspensionAdd_comp_of (a b : X ⟶ Y) (g : Y ⟶ Z) :
    of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 1 1 rfl (suspensionAdd a b) ≫
        of (E := ⟨Y, 0⟩) (F := ⟨Z, 0⟩) 0 0 rfl g =
      of (E := ⟨X, 0⟩) (F := ⟨Z, 0⟩) 1 1 rfl (suspensionAdd (a ≫ g) (b ≫ g)) := by
  have h1 : of (E := ⟨Y, 0⟩) (F := ⟨Z, 0⟩) 0 0 rfl g =
      of (E := ⟨Y, 0⟩) (F := ⟨Z, 0⟩) 1 1 rfl (suspension.map g) :=
    (of_suspension_map (E := ⟨Y, 0⟩) (F := ⟨Z, 0⟩) 0 0 rfl g rfl).symm
  have h2 : of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 1 1 rfl (suspensionAdd a b) ≫
        of (E := ⟨Y, 0⟩) (F := ⟨Z, 0⟩) 1 1 rfl (suspension.map g) =
      of (E := ⟨X, 0⟩) (F := ⟨Z, 0⟩) 1 1 rfl (suspensionAdd a b ≫ suspension.map g) :=
    of_comp_of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) (G := ⟨Z, 0⟩) 1 1 1 rfl rfl _ _
  rw [h1, h2]
  exact congrArg (of (E := ⟨X, 0⟩) (F := ⟨Z, 0⟩) 1 1 rfl)
    (PointedTopCat.suspensionAdd_comp a b g)

/-- The stable map of the sum of a pointed map `a : X ⟶ Y` and the constant map is the stable
map of `a`. -/
theorem of_suspensionAdd_constHom (a : X ⟶ Y) :
    of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 1 1 rfl (suspensionAdd a (constHom X Y)) =
      of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl a :=
  (of_eq_of_homotopic (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 1 1 rfl
    (PointedTopCat.homotopic_suspensionAdd_constHom a)).trans
      (of_suspension_map (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl a rfl)

/-- The stable map of the sum of the constant map and a pointed map `b : X ⟶ Y` is the stable
map of `b`. -/
theorem of_constHom_suspensionAdd (b : X ⟶ Y) :
    of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 1 1 rfl (suspensionAdd (constHom X Y) b) =
      of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl b :=
  (of_eq_of_homotopic (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 1 1 rfl
    (PointedTopCat.homotopic_constHom_suspensionAdd b)).trans
      (of_suspension_map (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl b rfl)

end StableMap

end FormalSuspension

end Topology
