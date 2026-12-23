/-
The cocycles of a surface with nodes.
-/
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.FundamentalGroup.CocycleCircle
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Fibre
import Mathlib.Topology.Separation.Connected

/-!
# The cocycles of a surface with nodes

If finitely many points of a space are glued in pairs and have small neighbourhoods that contract to
them, then the integer 1-cocycles of the glued space are those of the space before the gluing. This
applies to discs and annuli that are glued at boundary points. A cocycle of an annulus is a
coboundary if and only if it vanishes on a boundary circle, where every integer is a value.

## Main definitions

* `Supplements.Glued`: the glued space.
* `Supplements.IsConical`: the condition on the points.
* `Supplements.Ring`, `Supplements.ringLoop`: an annulus and its outer circle.

## Main results

* `Supplements.eq_zero_of_glued`, `Supplements.exists_cocycle_glued`
* `Supplements.exists_primitive_ring`, `Supplements.exists_cocycle_ring`
* `Supplements.isConical_sigma`
-/

open Set Topology StatementNotions.OpenModuli

universe u

namespace Supplements

section Nodes

variable {N : Type u} [TopologicalSpace N] {κ : Type*}

/-- The space in which the point `p k` is glued to `q k`, for every `k`. -/
abbrev Glued (p q : κ → N) : Type u := Quot fun x y => ∃ k, x = p k ∧ y = q k

/-- The point `s` has small neighbourhoods that contract to it. -/
def IsConical (s : N) : Prop :=
  ∀ V ∈ 𝓝 s, ∃ U ⊆ V, IsOpen U ∧ s ∈ U ∧ ∃ H : C(unitInterval × U, U),
    (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x) : N) = s) ∧ ∀ t (x : U), (x : N) = s → (H (t, x) : N) = s

/-- A cocycle vanishes on the paths in a finite set. -/
theorem eq_zero_of_finite [T1Space N] {A S : Set N} (hS : S.Finite) {c : ∀ x y : N, Path x y → ℤ}
    (hc : IsRelCocycle A c) {x y : N} (r : Path x y) (hr : ∀ t, r t ∈ S) : c _ _ r = 0 := by
  have h : (range r).Subsingleton := not_nontrivial_iff.1 fun h =>
    (isPreconnected_range r.continuous).infinite_of_nontrivial h
      (hS.subset (range_subset_iff.2 hr))
  exact (VanKampen.congr_of_forall_eq c r (Path.refl x) fun t =>
    h ⟨t, rfl⟩ ⟨0, r.source⟩).trans (hc.refl x)

/-- Finitely many conical points have a neighbourhood that contracts to them. -/
theorem exists_contraction [T2Space N] {S : Set N} (hS : S.Finite) (h : ∀ s ∈ S, IsConical s) :
    ∃ O : Set N, IsOpen O ∧ S ⊆ O ∧ ∃ (g : C(O, O)) (F : (ContinuousMap.id O).Homotopy g),
      (∀ x, (g x : N) ∈ S) ∧ ∀ t (x : O), (x : N) ∈ S → F (t, x) = x := by
  obtain ⟨U, hU, hd⟩ := hS.t2_separation
  choose V hVU hV hsV F hF₀ hF₁ hF using fun s : S => h s s.2 (U s) ((hU s).2.mem_nhds (hU s).1)
  have hst {s t : S} {x : N} (hs : x ∈ V s) (ht : x ∈ V t) : s = t :=
    Subtype.ext (hd.elim_set s.2 t.2 x (hVU s hs) (hVU t ht))
  let O := ⋃ s, V s
  let W (s : S) : Set (unitInterval × O) := {p | (p.2 : N) ∈ V s}
  let φ (s : S) : C(W s, O) :=
    ⟨fun p => ⟨F s (p.1.1, ⟨p.1.2, p.2⟩), mem_iUnion.2 ⟨s, Subtype.prop _⟩⟩, by fun_prop⟩
  let G : C(unitInterval × O, O) := ContinuousMap.liftCover W φ
    (fun s t p hs ht => by obtain rfl := hst hs ht; rfl) fun p => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 p.2.2
      exact ⟨s, ((hV s).preimage (by fun_prop)).mem_nhds hs⟩
  have hG (s : S) (t : unitInterval) (x : O) (hx : (x : N) ∈ V s) :
      (G (t, x) : N) = F s (t, ⟨x, hx⟩) :=
    congrArg Subtype.val (ContinuousMap.liftCover_coe (i := s) ⟨(t, x), hx⟩)
  refine ⟨O, isOpen_iUnion hV, fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, hsV _⟩,
    ⟨fun x => G (1, x), by fun_prop⟩, ⟨G, fun x => ?_, fun _ => rfl⟩, fun x => ?_, fun t x hx => ?_⟩
  all_goals obtain ⟨s, hs⟩ := mem_iUnion.1 x.2
  · exact Subtype.ext ((hG s 0 x hs).trans (congrArg Subtype.val (hF₀ s _)))
  · exact mem_of_eq_of_mem ((hG s 1 x hs).trans (hF₁ s _)) s.2
  · obtain rfl : s = ⟨x, hx⟩ := hst hs (hsV _)
    exact Subtype.ext ((hG _ t x hs).trans (hF _ t _ rfl))

/-- A cocycle is a coboundary if it vanishes on the images of a map homotopic to the identity. -/
theorem eq_sub_of_homotopy {g : C(N, N)} (F : (ContinuousMap.id N).Homotopy g) {A : Set N}
    {c : ∀ x y : N, Path x y → ℤ} (hc : IsRelCocycle A c) {x y : N} (r : Path x y)
    (h : c _ _ (r.map g.continuous) = 0) : c _ _ r = c _ _ (F.evalAt x) - c _ _ (F.evalAt y) := by
  have h' := hc.homotopic (Path.Homotopic.map_trans_evalAt F r)
  rw [hc.trans, hc.trans, h, add_zero] at h'
  exact eq_sub_of_add_eq h'

variable {p q : κ → N}

omit [TopologicalSpace N] in
/-- Only nodes are glued. -/
theorem eq_or_mem_of_glued {x y : N} (h : (Quot.mk _ x : Glued p q) = Quot.mk _ y) :
    x = y ∨ x ∈ range p ∪ range q ∧ y ∈ range p ∪ range q := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel x y h =>
    obtain ⟨k, rfl, rfl⟩ := h
    exact .inr ⟨.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩⟩
  | refl x => exact .inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm And.symm
  | trans x y z _ _ ih ih' =>
    obtain rfl | ih := ih
    · exact ih'
    obtain rfl | ih' := ih'
    · exact .inr ih
    · exact .inr ⟨ih.1, ih'.2⟩

omit [TopologicalSpace N] in
/-- A set that contains all nodes, or none, is the preimage of its image. -/
theorem preimage_image_glued {V : Set N}
    (h : range p ∪ range q ⊆ V ∨ V ⊆ (range p ∪ range q)ᶜ) :
    (Quot.mk _ ⁻¹' (Quot.mk _ '' V : Set (Glued p q)) : Set N) = V := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro y ⟨x, hx, hxy⟩
  obtain rfl | ⟨h₁, h₂⟩ := eq_or_mem_of_glued hxy
  · exact hx
  · exact h.elim (fun h => h h₂) fun h => absurd h₁ (h hx)

/-- The image of a neighbourhood of the nodes contracts along with it. -/
theorem exists_contraction_glued {O : Set N} (hO : IsOpen O) (hS : range p ∪ range q ⊆ O)
    {g : C(O, O)} (F : (ContinuousMap.id O).Homotopy g)
    (hF : ∀ t (x : O), (x : N) ∈ range p ∪ range q → F (t, x) = x) :
    ∃ (g' : C((Quot.mk _ '' O : Set (Glued p q)), (Quot.mk _ '' O : Set (Glued p q))))
      (F' : (ContinuousMap.id _).Homotopy g'),
      ∀ t (x : O), F' (t, ⟨Quot.mk _ x, x, x.2, rfl⟩) =
        ⟨Quot.mk _ (F (t, x)), _, (F (t, x)).2, rfl⟩ := by
  let W : Set (Glued p q) := Quot.mk _ '' O
  have hOW : O = Quot.mk _ ⁻¹' W := (preimage_image_glued (.inl hS)).symm
  let π : O → W := fun x => ⟨Quot.mk _ x, x, x.2, rfl⟩
  have hπ : IsQuotientMap π := (isQuotientMap_quot_mk.restrictPreimage_isOpen
    (isQuotientMap_quot_mk.isOpen_preimage.1 (hOW ▸ hO))).comp
      (Homeomorph.setCongr hOW).isQuotientMap
  let G : unitInterval × W → W := fun p => π (F (p.1, Function.surjInv hπ.surjective p.2))
  have hG (t : unitInterval) (x : O) : G (t, π x) = π (F (t, x)) := by
    have h := congrArg Subtype.val (Function.surjInv_eq hπ.surjective (π x))
    obtain h | ⟨h₁, h₂⟩ := eq_or_mem_of_glued h
    · exact congrArg (fun y => π (F (t, y))) (Subtype.ext h)
    · exact (congrArg π (hF t _ h₁)).trans ((Function.surjInv_eq hπ.surjective (π x)).trans
        (congrArg π (hF t x h₂)).symm)
  have hGc : Continuous G := hπ.continuous_lift_prod_right (by
    simp only [hG]
    exact hπ.continuous.comp F.continuous)
  refine ⟨⟨fun w => G (1, w), by fun_prop⟩, ⟨⟨G, hGc⟩, fun w => ?_, fun _ => rfl⟩, hG⟩
  obtain ⟨x, rfl⟩ := hπ.surjective w
  exact (hG 0 x).trans (congrArg π (F.apply_zero x))

/-- Off the nodes nothing is glued. -/
theorem isOpenEmbedding_glued (hS : IsClosed (range p ∪ range q)) :
    IsOpenEmbedding fun x : ((range p ∪ range q)ᶜ : Set N) => (Quot.mk _ x.1 : Glued p q) := by
  refine .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_subtype_val)
    (fun x y h => ?_) fun V hV => ?_
  · exact (eq_or_mem_of_glued h).elim Subtype.ext fun h => absurd h.1 x.2
  · refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    have h := hS.isOpen_compl.isOpenMap_subtype_val V hV
    rwa [← preimage_image_glued (p := p) (q := q) (.inr (image_val_subset)), image_image] at h

variable [Finite κ] [T2Space N]

instance : T1Space (Glued p q) where
  t1 z := by
    obtain ⟨x, rfl⟩ := Quot.exists_rep z
    refine isQuotientMap_quot_mk.isClosed_preimage.1 (Set.Finite.isClosed ?_)
    refine (((finite_range p).union (finite_range q)).insert x).subset fun y hy => ?_
    exact (eq_or_mem_of_glued hy).imp id And.left

variable (hp : ∀ k, IsConical (p k)) (hq : ∀ k, IsConical (q k))
include hp hq

/-- A cocycle on the glued space vanishes if it does so on the paths that come from `N`. -/
theorem eq_zero_of_glued {A : Set (Glued p q)} (e : relCocycles A)
    (h : ∀ {x y : N} (r : Path x y), e.1 _ _ (r.map continuous_quot_mk) = 0) : e = 0 := by
  have hS : (range p ∪ range q).Finite := (finite_range p).union (finite_range q)
  obtain ⟨O, hO, hSO, g, F, hg, hF⟩ := exists_contraction hS
    (by rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> simp only [hp, hq])
  obtain ⟨g', F', hF'⟩ := exists_contraction_glued hO hSO F hF
  have hi := isOpenEmbedding_glued hS.isClosed
  have hW : IsOpen (Quot.mk _ '' O : Set (Glued p q)) := isQuotientMap_quot_mk.isOpen_preimage.1
    ((preimage_image_glued (.inl hSO)).symm ▸ hO)
  refine Subtype.ext (funext fun x => funext fun y => funext fun r =>
    e.2.eq_zero_of_cover (B := univ) hi.isOpen_range hW (fun z _ => ?_) (fun {x y} r _ hr => ?_) r
      fun _ => mem_univ _)
  · obtain ⟨x, rfl⟩ := Quot.exists_rep z
    exact (em (x ∈ range p ∪ range q)).elim (fun h => .inr ⟨x, hSO h, rfl⟩)
      fun h => .inl ⟨⟨x, h⟩, rfl⟩
  obtain hr | hr := hr
  · exact (VanKampen.congr_of_forall_eq e.1 _ _ fun t => (apply_liftPath hi r hr t).symm).trans
      (h ((liftPath hi r hr).map continuous_subtype_val))
  · have he := ((relRestrict ⟨_, continuous_subtype_val⟩
      (mapsTo_empty (Subtype.val : (Quot.mk _ '' O : Set (Glued p q)) → _) A)).φ₁ e).2
    have h₀ := eq_sub_of_homotopy F' he (r.subtypeMk hr) <| eq_zero_of_finite
      (hS.image (Quot.mk _)) e.2 _ fun t => by
        obtain ⟨x, hx, hxt⟩ := hr t
        have h' := hF' 1 ⟨x, hx⟩
        simp only [F'.apply_one, F.apply_one] at h'
        exact ⟨_, hg ⟨x, hx⟩, (congrArg Subtype.val h').symm.trans
          (congrArg (fun w => (g' w : Glued p q)) (Subtype.ext hxt))⟩
    have h₁ (w : (Quot.mk _ '' O : Set (Glued p q))) :
        e.1 _ _ ((F'.evalAt w).map continuous_subtype_val) = 0 := by
      obtain ⟨_, x, hx, rfl⟩ := w
      exact (VanKampen.congr_of_forall_eq e.1 _ _ fun t => congrArg Subtype.val
        (hF' t ⟨x, hx⟩)).trans (h ((F.evalAt ⟨x, hx⟩).map continuous_subtype_val))
    exact h₀.trans ((congrArg₂ _ (h₁ _) (h₁ _)).trans (sub_zero 0))

/-- Every cocycle on `N` comes from the glued space. -/
theorem exists_cocycle_glued {A : Set (Glued p q)} (hA : A.Finite) (c : relCocycles (∅ : Set N)) :
    ∃ e : relCocycles A,
      ∀ {x y : N} (r : Path x y), e.1 _ _ (r.map continuous_quot_mk) = c.1 _ _ r := by
  have hS : (range p ∪ range q).Finite := (finite_range p).union (finite_range q)
  obtain ⟨O, hO, hSO, g, F, hg, hF⟩ := exists_contraction hS
    (by rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> simp only [hp, hq])
  have hi := isOpenEmbedding_glued hS.isClosed
  have hOW := preimage_image_glued (.inl hSO)
  have hW : IsOpen (Quot.mk _ '' O : Set (Glued p q)) :=
    isQuotientMap_quot_mk.isOpen_preimage.1 (hOW.symm ▸ hO)
  -- near the nodes the cocycle is the coboundary of the function `f`
  let φ (x : O) : ℤ := c.1 _ _ ((F.evalAt x).map continuous_subtype_val)
  have hφ (x : O) (hx : (x : N) ∈ range p ∪ range q) : φ x = 0 :=
    (VanKampen.congr_of_forall_eq c.1 _ _ fun t => congrArg Subtype.val (hF t x hx)).trans
      (c.2.refl x)
  have hcφ {x y : O} (r : Path x y) : c.1 _ _ (r.map continuous_subtype_val) = φ x - φ y :=
    eq_sub_of_homotopy F ((relRestrict ⟨_, continuous_subtype_val⟩
      (mapsTo_empty (Subtype.val : O → N) ∅)).φ₁ c).2 r
        (eq_zero_of_finite hS c.2 _ fun t => hg (r t))
  classical
  let f : Glued p q → ℤ := Quot.lift (fun x => if hx : x ∈ O then φ ⟨x, hx⟩ else 0) (by
    rintro _ _ ⟨k, rfl, rfl⟩
    have h₁ : p k ∈ range p ∪ range q := .inl ⟨k, rfl⟩
    have h₂ : q k ∈ range p ∪ range q := .inr ⟨k, rfl⟩
    rw [dif_pos (hSO h₁), dif_pos (hSO h₂), hφ ⟨_, _⟩ h₁, hφ ⟨_, _⟩ h₂])
  have hf (x : O) : f (Quot.mk _ x) = φ x := dif_pos x.2
  obtain ⟨e, he, he₁, he₂⟩ := exists_isRelCocycle_glue hi hW.isOpenEmbedding_subtypeVal (fun z => by
      obtain ⟨x, rfl⟩ := Quot.exists_rep z
      exact (em (x ∈ range p ∪ range q)).elim (fun h => .inr ⟨⟨_, x, hSO h, rfl⟩, rfl⟩)
        fun h => .inl ⟨⟨x, h⟩, rfl⟩)
    ((relRestrict ⟨_, continuous_subtype_val⟩ (mapsTo_empty Subtype.val ∅)).φ₁ c).2
    (relCoboundary ∅ ⟨fun w => -f w.1, fun _ h => h.elim⟩).2
    fun {x y x' y'} r r' h => by
      have hr (t) : (r t : N) ∈ O := hOW.subset (mem_preimage.2 (h t ▸ (r' t).2))
      have h₀ := (congrArg f (h 0)).symm.trans (hf ⟨_, hr 0⟩)
      have h₁ := (congrArg f (h 1)).symm.trans (hf ⟨_, hr 1⟩)
      have h' := hcφ ((r.map continuous_subtype_val).subtypeMk hr)
      simp only [Path.source, Path.target] at h₀ h₁
      change c.1 _ _ (r.map continuous_subtype_val) = -f y' - -f x'
      rw [h₀, h₁, neg_sub_neg]
      exact h'
  refine ⟨⟨e, he.trans, he.homotopic, fun r hr => eq_zero_of_finite hA he r hr⟩, fun {x y} r => ?_⟩
  let d := (relRestrict ⟨_, continuous_quot_mk⟩ (mapsTo_empty (Quot.mk _ : N → Glued p q) ∅)).φ₁
    ⟨e, he⟩ - c
  refine sub_eq_zero.1 (d.2.eq_zero_of_cover hS.isClosed.isOpen_compl hO (B := univ) (fun x _ => ?_)
    (fun r _ hr => ?_) r fun _ => mem_univ _)
  · exact (em (x ∈ range p ∪ range q)).elim (fun h => .inr (hSO h)) .inl
  obtain hr | hr := hr
  · exact sub_eq_zero.2 (he₁ (r.subtypeMk hr))
  · have h := he₂ ((r.subtypeMk hr).map (Y := (Quot.mk _ '' O : Set (Glued p q)))
      (f := fun x => ⟨Quot.mk _ x, x, x.2, rfl⟩)
      ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _))
    exact sub_eq_zero.2 (h.trans ((neg_sub_neg _ _).trans ((congrArg₂ _ (hf _) (hf _)).trans
      (hcφ (r.subtypeMk hr)).symm)))

end Nodes

section Annulus

/-- The annulus `1 / 2 ≤ |z| ≤ 1`. -/
abbrev Ring : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- The boundary circle from `1` to `1`. -/
noncomputable def ringLoop : Path (⟨1, by norm_num⟩ : Ring) ⟨1, by norm_num⟩ where
  toFun t := ⟨Circle.exp (2 * Real.pi * t),
    show _ ∧ _ by rw [Circle.norm_coe]; norm_num⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem norm_ring_pos (z : Ring) : 0 < ‖(z : ℂ)‖ := one_half_pos.trans_le z.2.1

/-- The direction of a point of the annulus. -/
noncomputable def ringAngle : C(Ring, Circle) where
  toFun z := ⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), by simp [Submonoid.unitSphere, (norm_ring_pos z).ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop (disch := exact fun z => (norm_ring_pos z).ne')

/-- A cocycle on the annulus that vanishes on the circle is a coboundary. -/
theorem exists_primitive_ring (c : relCocycles (∅ : Set Ring)) (h : c.1 _ _ ringLoop = 0) :
    ∃ f : Ring → ℤ, ∀ {x y : Ring} (r : Path x y), c.1 _ _ r = f y - f x := by
  let i : C(Circle, Ring) :=
    ⟨fun w => ⟨w, show _ ∧ _ by rw [Circle.norm_coe]; norm_num⟩, by fun_prop⟩
  have hc := c.2.isCocycleOn univ
  obtain ⟨t, ht⟩ := hc.exists_isPotentialAlong_circle (c := i)
    (congrArg Multiplicative.ofAdd ((VanKampen.congr_of_forall_eq c.1 _ _ fun _ => rfl).trans h))
  let F : (i.comp ringAngle).Homotopy (.id Ring) :=
    { toFun := fun p => ⟨((1 - p.1 : ℝ) * ‖(p.2 : ℂ)‖⁻¹ + p.1) • (p.2 : ℂ), by
        have h := norm_ring_pos p.2
        obtain ⟨h₁, h₂⟩ := p.1.2
        obtain ⟨h₃, h₄⟩ := p.2.2
        have h₅ := sub_nonneg.2 h₂
        change _ ∧ _
        rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, mul_assoc,
          inv_mul_cancel₀ h.ne']
        constructor <;> nlinarith⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop (disch := exact fun p => (norm_ring_pos p.2).ne')
      map_zero_left := fun z => Subtype.ext (congrArg (· • (z : ℂ))
        (by simp : (1 - ((0 : unitInterval) : ℝ)) * ‖(z : ℂ)‖⁻¹ + (0 : unitInterval) = _))
      map_one_left := fun z => by simp }
  exact ⟨_, fun r => (congrArg Multiplicative.toAdd (VanKampen.IsPotentialAlong.of_homotopy hc
    (ht.comp ringAngle) F r)).trans (neg_add_eq_sub _ _)⟩

/-- There is a cocycle with value `1` on the circle. -/
theorem exists_cocycle_ring : ∃ c : relCocycles (∅ : Set Ring), c.1 _ _ ringLoop = 1 := by
  have key {x y : Ring} (r : Path x y) : ∃ n : ℤ, (n : ℝ) = Circle.displacement ringAngle r -
      (Complex.arg (ringAngle y) - Complex.arg (ringAngle x)) / (2 * Real.pi) := by
    obtain ⟨L, hL⟩ := Circle.exists_angle ringAngle r
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hL 0).trans ((congrArg ringAngle r.source).trans
      (Circle.exp_arg _).symm))
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hL 1).trans ((congrArg ringAngle r.target).trans
      (Circle.exp_arg _).symm))
    refine ⟨n - m, ?_⟩
    rw [Circle.displacement_eq ringAngle r L hL, hm, hn]
    push_cast
    field_simp
    ring
  choose n hn using @key
  refine ⟨⟨fun x y r => n r, fun p q => Int.cast_injective (α := ℝ) ?_,
    fun h => Int.cast_injective (α := ℝ) ?_, fun p h => (h 0).elim⟩, Int.cast_injective (α := ℝ) ?_⟩
  · push_cast
    rw [hn, hn, hn, Circle.displacement_trans]
    ring
  · rw [hn, hn, Circle.displacement_homotopic _ h]
  · rw [hn, sub_self, zero_div, sub_zero, Circle.displacement_eq ringAngle ringLoop
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ fun t => Circle.ext ?_]
    · simp [Real.pi_ne_zero]
    · exact (by rw [Circle.norm_coe, inv_one, one_smul] : (Circle.exp (2 * Real.pi * t) : ℂ) =
        ‖(Circle.exp (2 * Real.pi * t) : ℂ)‖⁻¹ • (Circle.exp (2 * Real.pi * t) : ℂ))

/-- The boundary points of discs and annuli have small neighbourhoods that contract to them. -/
theorem isConical_sigma {V : Type*} {S : V → Set ℂ} (i : V) (z : S i) (hz : ‖(z : ℂ)‖ = 1)
    (h : S i = Metric.closedBall 0 1 ∨ S i = Ring) : IsConical (⟨i, z⟩ : Σ i, S i) := by
  intro O hO
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (continuous_sigmaMk.continuousAt hO)
  have hmem : ∀ x : Σ i, S i, x.1 = i → (x.2 : ℂ) ∈ S i := by
    rintro ⟨_, x⟩ rfl
    exact x.2
  have hval : Continuous fun x : Σ i, S i => (x.2 : ℂ) := continuous_sigma fun _ =>
    continuous_subtype_val
  let U : Set (Σ i, S i) := {x | x.1 = i ∧ (x.2 : ℂ) ∈ Metric.ball (z : ℂ) (min ε (1 / 4))}
  have hU (p : unitInterval × U) : (1 - p.1 : ℝ) • (p.2.1.2 : ℂ) + (p.1 : ℝ) • (z : ℂ) ∈
      S i ∩ Metric.ball (z : ℂ) (min ε (1 / 4)) := by
    have h₀ := convex_ball (z : ℂ) (min ε (1 / 4)) p.2.2.2 (Metric.mem_ball_self (by positivity))
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
    have h₁ : (p.2.1.2 : ℂ) ∈ Metric.closedBall 0 1 := h.elim (fun h => h ▸ hmem _ p.2.2.1) fun h =>
      mem_closedBall_zero_iff.2 (h ▸ hmem _ p.2.2.1 :).2
    have h₂ := convex_closedBall (0 : ℂ) 1 h₁ (mem_closedBall_zero_iff.2 hz.le)
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
    refine ⟨h.elim (fun h => h.ge h₂) fun h => h.ge ⟨?_, mem_closedBall_zero_iff.1 h₂⟩, h₀⟩
    have h₃ := norm_sub_norm_le (z : ℂ) ((1 - p.1 : ℝ) • (p.2.1.2 : ℂ) + (p.1 : ℝ) • (z : ℂ))
    have h₄ := (mem_ball_iff_norm'.1 h₀).trans_le (min_le_right _ _)
    linarith
  refine ⟨U, ?_, ?_, ⟨rfl, Metric.mem_ball_self (by positivity)⟩,
    ⟨fun p => ⟨⟨i, _, (hU p).1⟩, rfl, (hU p).2⟩, ?_⟩, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · rintro ⟨_, x⟩ ⟨rfl, hx⟩
    exact hεO (Metric.ball_subset_ball (min_le_left _ _) hx)
  · exact isOpen_sigma_iff.2 fun j => (isOpen_const (p := j = i)).and
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  · refine Continuous.subtype_mk (continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _)) _
    have := hval.comp (continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := U)))
    fun_prop
  · obtain ⟨⟨_, x⟩, rfl, hx⟩ := x
    simp
  · simp
  · obtain ⟨x, hxU⟩ := x
    obtain rfl : x = ⟨i, z⟩ := hx
    exact congrArg (Sigma.mk i) (Subtype.ext (by
      change (1 - t : ℝ) • (z : ℂ) + (t : ℝ) • (z : ℂ) = z
      rw [← add_smul, sub_add_cancel, one_smul]))

end Annulus

end Supplements
