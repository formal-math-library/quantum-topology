/-
Directions of the ribbons at the coupons of a ribbon diagram over a surface are invariant under
isotopy.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.SurfaceTurn
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# Directions of ribbons at coupons over a surface

At a base of a coupon an attached ribbon is directed into the coupon or out of it. An isotopy of
diagrams over a surface carries every coupon onto a coupon, base onto base, from left to right, and
a ribbon attached to a base onto a ribbon attached to the same base and directed the same way there.
So the lists of these directions along the two bases of the coupons are the same for isotopic
diagrams.

## Main results

* `RibbonGraphB.couponDirections`: the set of the pairs of lists of directions, into the coupon
  or out of it, of the ribbons attached along the bottom base and along the top base of a coupon
  of a ribbon graph.
* `RibbonGraphB.SurfaceDiagram.Isomorphic.couponDirections_eq`: isomorphic diagrams over a
  surface have the same such pairs.
* `RibbonGraphB.SurfaceDiagram.isomorphic_of_mk_eq`: diagrams with the same class are
  isomorphic.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

namespace RibbonGraphB

/-- The directions of the ribbons at the coupons of a ribbon graph: the set of the pairs, one for
each coupon, of the list of the directions of the ribbons attached along its bottom base and the
list of those attached along its top base. The direction of a ribbon at an attached base is
`true` when the ribbon is directed into the coupon there, that is, when the base is the last
point of the ribbon, and `false` when it is directed out of the coupon. -/
def couponDirections (Γ : RibbonGraphB) : Set (List Bool × List Bool) :=
  range fun c => ((Γ.legs c false).map fun b => b.2 == Γ.dir b.1,
    (Γ.legs c true).map fun b => b.2 == Γ.dir b.1)

/-- Every pair of lists of directions of the ribbons along the two bases of a coupon has `N`
terms in all, which are all `true` or all `false`, exactly when every coupon has `N` bases of
ribbons attached, all directed into it or all directed out of it. -/
theorem forall_mem_couponDirections_iff (Γ : RibbonGraphB) (N : ℕ) :
    (∀ w ∈ Γ.couponDirections, w.1.length + w.2.length = N ∧
      ((∀ f ∈ w.1 ++ w.2, f = true) ∨ ∀ f ∈ w.1 ++ w.2, f = false)) ↔
    ∀ c, (Γ.legs c false).length + (Γ.legs c true).length = N ∧
      ((∀ top, ∀ b ∈ Γ.legs c top, Γ.dir b.1 = b.2) ∨
        ∀ top, ∀ b ∈ Γ.legs c top, Γ.dir b.1 = !b.2) := by
  have key : ∀ (b : Fin Γ.ribbons × Bool), ((b.2 == Γ.dir b.1) = true ↔ Γ.dir b.1 = b.2) ∧
      ((b.2 == Γ.dir b.1) = false ↔ Γ.dir b.1 = !b.2) := by
    intro b
    cases b.2 <;> cases Γ.dir b.1 <;> simp
  unfold couponDirections
  rw [Set.forall_mem_range]
  refine forall_congr' fun c => and_congr (by simp) (or_congr ?_ ?_)
  · constructor
    · intro h top b hb
      refine (key b).1.1 (h _ (List.mem_append.2 ?_))
      cases top
      · exact Or.inl (List.mem_map.2 ⟨b, hb, rfl⟩)
      · exact Or.inr (List.mem_map.2 ⟨b, hb, rfl⟩)
    · intro h f hf
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact (key b).1.2 (h false b hb)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact (key b).1.2 (h true b hb)
  · constructor
    · intro h top b hb
      refine (key b).2.1 (h _ (List.mem_append.2 ?_))
      cases top
      · exact Or.inl (List.mem_map.2 ⟨b, hb, rfl⟩)
      · exact Or.inr (List.mem_map.2 ⟨b, hb, rfl⟩)
    · intro h f hf
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact (key b).2.2 (h false b hb)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact (key b).2.2 (h true b hb)

/-- Two lists related term by term to the same list have the same images under two maps that
agree on terms related to the same term. -/
theorem map_eq_map_of_forall₂ {α β γ δ : Type*} {R : α → γ → Prop} {R' : β → γ → Prop}
    {f : α → δ} {f' : β → δ} {l : List α} {l' : List β} {xs : List γ}
    (h : List.Forall₂ R l xs) (h' : List.Forall₂ R' l' xs)
    (hf : ∀ a ∈ l, ∀ b ∈ l', ∀ x ∈ xs, R a x → R' b x → f a = f' b) :
    l.map f = l'.map f' := by
  induction h generalizing l' with
  | nil =>
    rw [List.forall₂_nil_right_iff.1 h']
    rfl
  | cons hab _ ih =>
    obtain ⟨b, l'', hb, hl'', rfl⟩ := List.forall₂_cons_right_iff.1 h'
    rw [List.map_cons, List.map_cons,
      hf _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self hab hb,
      ih hl'' fun a ha b hb x hx =>
        hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) x
          (List.mem_cons_of_mem _ hx)]

/-- Every term of a list related term by term to a second list is related to a term of the
second. -/
theorem exists_mem_of_forall₂_left {α β : Type*} {R : α → β → Prop} {l : List α} {ys : List β}
    (h : List.Forall₂ R l ys) {a : α} (ha : a ∈ l) : ∃ y ∈ ys, R a y := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hy'⟩ := ih ha
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

/-- Every term of the second of two lists related term by term is related to a term of the
first. -/
theorem exists_mem_of_forall₂_right {α β : Type*} {R : α → β → Prop} {l : List α} {ys : List β}
    (h : List.Forall₂ R l ys) {y : β} (hy : y ∈ ys) : ∃ a ∈ l, R a y := by
  induction h with
  | nil => simp at hy
  | cons hab _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, ha'⟩ := ih hy
      exact ⟨a, List.mem_cons_of_mem _ ha, ha'⟩

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M]

/-- The differential of a map of `M × ℝ` commutes with multiples. -/
theorem spaceMapDeriv_smul (G : M × ℝ → M × ℝ) (p : M × ℝ) (a : ℝ) (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv G p (a • v) = a • spaceMapDeriv G p v := by
  have h := triple_add_smul (F := (ℝ × ℝ) × ℝ)
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) p :
      (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ)
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) p :
      (ℝ × ℝ) × ℝ →L[ℝ] ℝ)
    ((v.1, v.2.1), v.2.2) 0 a 0
  rw [smul_zero, add_zero, zero_smul, add_zero] at h
  exact h

/-- The chain rule on the unit square: if on the unit square the square `κ'` is the image of
the square `κ` under a map `G` of `M × ℝ`, then at a point of the unit square the differential
of `κ'` is the image of the differential of `κ` under the differential of `G`. -/
theorem spaceDeriv_eq_spaceMapDeriv_of_eqOn {κ κ' : ℝ × ℝ → M × ℝ} {G : M × ℝ → M × ℝ}
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (hκ : ∀ y ∈ unitSquare, κ' y = G (κ y))
    (hκ₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ y).1) q)
    (hκ₂ : DifferentiableAt ℝ (fun y => (κ y).2) q)
    (hκ'₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ' y).1) q)
    (hκ'₂ : DifferentiableAt ℝ (fun y => (κ' y).2) q)
    (hG₁ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) (κ q))
    (hG₂ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) (κ q))
    (u : ℝ × ℝ) :
    spaceDeriv κ' q u = spaceMapDeriv G (κ q) (spaceDeriv κ q u) := by
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      ((UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq)
  have hκ₂' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun y => (κ y).2) q :=
    hκ₂.mdifferentiableAt
  have hκ'₂' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun y => (κ' y).2) q :=
    hκ'₂.mdifferentiableAt
  have hκm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) κ q :=
    hκ₁.prodMk hκ₂'
  have hκd : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) κ q =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ y).1) q).prod
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun y => (κ y).2) q) :=
    mfderiv_prodMk hκ₁ hκ₂'
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ' y).1) q =
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) (κ q)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) κ q) := by
    have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ' y).1) unitSquare q =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ((fun y => (G y).1) ∘ κ) unitSquare q :=
      mfderivWithin_congr (fun y hy => congrArg Prod.fst (hκ y hy))
        (congrArg Prod.fst (hκ q hq))
    rw [mfderivWithin_eq_mfderiv hU hκ'₁, mfderivWithin_eq_mfderiv hU (hG₁.comp q hκm),
      mfderiv_comp q hG₁ hκm] at h1
    exact h1
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun y => (κ' y).2) q =
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) (κ q)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) κ q) := by
    have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun y => (κ' y).2) unitSquare q =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ((fun y => (G y).2) ∘ κ) unitSquare q :=
      mfderivWithin_congr (fun y hy => congrArg Prod.snd (hκ y hy))
        (congrArg Prod.snd (hκ q hq))
    rw [mfderivWithin_eq_mfderiv hU hκ'₂', mfderivWithin_eq_mfderiv hU (hG₂.comp q hκm),
      mfderiv_comp q hG₂ hκm] at h1
    exact h1
  have hκu : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) κ q u : (ℝ × ℝ) × ℝ) =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ y).1) q u : ℝ × ℝ),
        fderiv ℝ (fun y => (κ y).2) q u) := by
    rw [hκd]
    show (_, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun y => (κ y).2) q u) = _
    rw [mfderiv_eq_fderiv]
    rfl
  have k1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ' y).1) q u : ℝ × ℝ) =
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) (κ q)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ y).1) q u : ℝ × ℝ),
          fderiv ℝ (fun y => (κ y).2) q u) :=
    (congrArg (fun L => L u) e1).trans
      (congrArg (fun w : (ℝ × ℝ) × ℝ =>
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) (κ q) :
          (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ) w) hκu)
  have k2 : fderiv ℝ (fun y => (κ' y).2) q u =
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) (κ q)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (κ y).1) q u : ℝ × ℝ),
          fderiv ℝ (fun y => (κ y).2) q u) := by
    have k3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun y => (κ' y).2) q u =
        fderiv ℝ (fun y => (κ' y).2) q u := by rw [mfderiv_eq_fderiv]; rfl
    exact k3.symm.trans ((congrArg (fun L => L u) e2).trans
      (congrArg (fun w : (ℝ × ℝ) × ℝ =>
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) (κ q) :
          (ℝ × ℝ) × ℝ →L[ℝ] ℝ) w) hκu))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg Prod.fst k1 :)
  · exact (congrArg Prod.snd k1 :)
  · exact k2

namespace SurfaceDiagram

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Every base attached to a base of a coupon is attached at some point of that base. -/
theorem exists_isSurfaceLegAt (D : SurfaceDiagram U A B) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) :
    ∃ x ∈ Ioo (0 : ℝ) 1,
      IsSurfaceLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x := by
  obtain ⟨xs, -, hxs, h⟩ := D.legs_attached c top
  obtain ⟨x, hx, hx'⟩ := exists_mem_of_forall₂_left h hb
  exact ⟨x, hxs x hx, hx'⟩

/-- A base of a ribbon is attached to a base of a coupon at one point only. -/
theorem eq_of_isSurfaceLegAt (D : SurfaceDiagram U A B) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (h : IsSurfaceLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x)
    (h' : D.strand b.1 (level b.2) = D.plaque c (y, level top)) : x = y :=
  congrArg Prod.fst (D.plaque_injective c c _ _ (Diagram.mem_unitSquare_level hx top)
    (Diagram.mem_unitSquare_level hy top) (h.1.symm.trans h')).2

/-- Two bases of ribbons attached to bases of coupons at the same point are the same base. -/
theorem eq_of_mem_legs_of_strand_eq (D : SurfaceDiagram U A B) {c c' : Fin D.graph.coupons}
    {top top' : Bool} {b b' : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top)
    (_hb' : b' ∈ D.graph.legs c' top')
    (h : D.strand b.1 (level b.2) = D.strand b'.1 (level b'.2)) : b = b' := by
  obtain ⟨hr, hs⟩ := D.strand_injective b.1 b'.1 _ _ (Diagram.level_mem b.2)
    (Diagram.level_mem b'.2) h
  rcases hs with hs | ⟨han, -⟩
  · exact Prod.ext hr (Diagram.level_inj hs)
  · exact absurd hb (D.graph.annular_not_leg b.1 b.2 c top han)

/-- If a differentiable map of `M × ℝ` carries a coupon onto a coupon, as parametrised squares,
and a ribbon attached to a base of the first onto a ribbon attached to the same base of the
second at the same point, keeping the direction of the velocity, then the two ribbons have the
same direction with respect to the attached ends. -/
theorem beq_dir_eq_of_isSurfaceLegAt {D D' : SurfaceDiagram U A B} {G : M × ℝ → M × ℝ}
    (hG₁ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) p)
    (hG₂ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) p)
    {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons} {top : Bool}
    (hκ : ∀ q ∈ unitSquare, D'.plaque c' q = G (D.plaque c q))
    {r : Fin D.graph.ribbons} {e : Bool} {r' : Fin D'.graph.ribbons} {e' : Bool} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hleg : IsSurfaceLegAt (D.strand r) (D.framing r) (D.plaque c) e top x)
    (hleg' : IsSurfaceLegAt (D'.strand r') (D'.framing r') (D'.plaque c') e' top x)
    {α α' : ℝ} (hα : 0 < α) (hα' : 0 < α')
    (hτ : spaceMapDeriv G (D.strand r (level e))
        ((α * outward (D.graph.dir r)) • spaceDeriv (D.strand r) (level e) 1) =
      (α' * outward (D'.graph.dir r')) • spaceDeriv (D'.strand r') (level e') 1) :
    (e == D.graph.dir r) = (e' == D'.graph.dir r') := by
  have hq : (x, level top) ∈ unitSquare := Diagram.mem_unitSquare_level hx top
  -- the differential of the second coupon is the image of the differential of the first
  have hd : ∀ u, spaceDeriv (D'.plaque c') (x, level top) u =
      spaceMapDeriv G (D.plaque c (x, level top)) (spaceDeriv (D.plaque c) (x, level top) u) :=
    spaceDeriv_eq_spaceMapDeriv_of_eqOn hq hκ
      ((D.plaque_contMDiff c).1.mdifferentiableAt (by simp))
      (((D.plaque_contMDiff c).2.differentiable (by simp)).differentiableAt)
      ((D'.plaque_contMDiff c').1.mdifferentiableAt (by simp))
      (((D'.plaque_contMDiff c').2.differentiable (by simp)).differentiableAt) (hG₁ _) (hG₂ _)
  obtain ⟨hp, ⟨a, b, hb, hv⟩, -⟩ := hleg
  obtain ⟨-, ⟨a', b', hb', hv'⟩, -⟩ := hleg'
  have hoe : ∀ ε : Bool, outward ε * outward ε = 1 := by
    intro ε
    cases ε <;> simp [outward]
  -- the velocities at the attached ends, as images of vectors of the plane
  have hγ : spaceDeriv (D.strand r) (level e) 1 = spaceDeriv (D.plaque c) (x, level top)
      (-outward e * a, -outward e * (b * outward top)) := by
    rw [spaceDeriv_apply_eq_add]
    have : spaceDeriv (D.strand r) (level e) 1 =
        (-outward e) • (-outward e • spaceDeriv (D.strand r) (level e) 1) := by
      rw [smul_smul, neg_mul_neg, hoe, one_smul]
    rw [this, hv, smul_add, smul_smul, smul_smul]
  have hγ' : spaceDeriv (D'.strand r') (level e') 1 = spaceDeriv (D'.plaque c') (x, level top)
      (-outward e' * a', -outward e' * (b' * outward top)) := by
    rw [spaceDeriv_apply_eq_add]
    have : spaceDeriv (D'.strand r') (level e') 1 =
        (-outward e') • (-outward e' • spaceDeriv (D'.strand r') (level e') 1) := by
      rw [smul_smul, neg_mul_neg, hoe, one_smul]
    rw [this, hv', smul_add, smul_smul, smul_smul]
  rw [hγ, hγ', hp, spaceMapDeriv_smul, ← hd, ← spaceDeriv_smul, ← spaceDeriv_smul] at hτ
  have h2 := congrArg Prod.snd (D'.plaque_immersion c' _ hq hτ)
  simp only [Prod.smul_mk, smul_eq_mul] at h2
  have h3 : (α * b) * (outward (D.graph.dir r) * outward e) =
      (α' * b') * (outward (D'.graph.dir r') * outward e') := by
    have h4 : outward top ≠ 0 := by cases top <;> simp [outward]
    apply mul_right_cancel₀ h4
    apply neg_injective
    linear_combination h2
  have h5 : 0 < α * b := mul_pos hα hb
  have h6 : 0 < α' * b' := mul_pos hα' hb'
  clear hτ h2 hγ hγ' hv hv' hp hκ hd
  generalize D.graph.dir r = d at h3 ⊢
  generalize D'.graph.dir r' = d' at h3 ⊢
  cases e <;> cases e' <;> cases d <;> cases d' <;>
    simp only [outward, if_true] at h3 <;>
    first | rfl | (exfalso; simp at h3; nlinarith)

/-- A differentiable map of `M × ℝ` that carries the figure of a diagram onto the figure of a
second diagram, and a coupon of the first onto a coupon of the second, carries every ribbon
attached to a base of the first coupon onto a ribbon attached to the same base of the second at
the same point, with the same direction there. -/
theorem exists_leg_of_figure_eq_mapSpace {D D' : SurfaceDiagram U A B} {G : M × ℝ → M × ℝ}
    (hG₁ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) p)
    (hG₂ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) p)
    (hfig : D'.figure = D.figure.mapSpace G) {c : Fin D.graph.coupons}
    {c' : Fin D'.graph.coupons} (hκ : ∀ q ∈ unitSquare, D'.plaque c' q = G (D.plaque c q))
    {top : Bool} {b : Fin D.graph.ribbons × Bool} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hleg : IsSurfaceLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x) :
    ∃ b' ∈ D'.graph.legs c' top,
      IsSurfaceLegAt (D'.strand b'.1) (D'.framing b'.1) (D'.plaque c') b'.2 top x ∧
        (b.2 == D.graph.dir b.1) = (b'.2 == D'.graph.dir b'.1) := by
  obtain ⟨r, e⟩ := b
  have hfig1 : D'.figure.1 = (D.figure.mapSpace G).1 := congrArg Prod.fst hfig
  have hq : (x, level top) ∈ unitSquare := Diagram.mem_unitSquare_level hx top
  -- the image of the attached end
  have h2 : ((fun z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      (G z.1, spaceMapDeriv G z.1 z.2.1, spaceMapDeriv G z.1 z.2.2.1, z.2.2.2))
      (D.strand r (level e), (1 * outward (D.graph.dir r)) • spaceDeriv (D.strand r) (level e) 1,
        (1 : ℝ) • D.framing r (level e) + (0 : ℝ) • spaceDeriv (D.strand r) (level e) 1,
        D.colouring.ribbon r)) ∈ (D.figure.mapSpace G).1 :=
    mem_image_of_mem _ ⟨r, level e, Diagram.level_mem e, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [← hfig1] at h2
  obtain ⟨r', s', hs', a', ha', b', -, c'', heq⟩ := h2
  have hpt : G (D.strand r (level e)) = D'.strand r' s' := congrArg Prod.fst heq
  have hvel : spaceMapDeriv G (D.strand r (level e))
      ((1 * outward (D.graph.dir r)) • spaceDeriv (D.strand r) (level e) 1) =
      (a' * outward (D'.graph.dir r')) • spaceDeriv (D'.strand r') s' 1 :=
    congrArg (fun z => z.2.1) heq
  have h3 : D'.strand r' s' = D'.plaque c' (x, level top) := by
    rw [← hpt, hleg.1, hκ _ hq]
  obtain ⟨e', top', hb', rfl, htop⟩ := D'.strand_plaque r' c' s' _ hs' hq h3
  have htop' : top' = top := (Diagram.level_inj htop).symm
  subst htop'
  obtain ⟨x', hx', hleg'⟩ := D'.exists_isSurfaceLegAt hb'
  obtain rfl : x' = x := D'.eq_of_isSurfaceLegAt hx' hx hleg' h3
  exact ⟨(r', e'), hb', hleg',
    beq_dir_eq_of_isSurfaceLegAt hG₁ hG₂ hκ hx' hleg hleg' one_pos ha' hvel⟩

/-- A map of `M × ℝ` that is injective on a diagram and carries its figure onto the figure of a
second diagram, and a coupon of the first onto a coupon of the second, carries onto every ribbon
attached to a base of the second coupon a ribbon attached to the same base of the first at the
same point. -/
theorem exists_leg_of_figure_eq_mapSpace_symm {D D' : SurfaceDiagram U A B}
    {G : M × ℝ → M × ℝ} (hinj : InjOn G D.support) (hfig : D'.figure = D.figure.mapSpace G)
    {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons}
    (hκ : ∀ q ∈ unitSquare, D'.plaque c' q = G (D.plaque c q)) {top : Bool}
    {b' : Fin D'.graph.ribbons × Bool} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hleg' : IsSurfaceLegAt (D'.strand b'.1) (D'.framing b'.1) (D'.plaque c') b'.2 top x) :
    ∃ b ∈ D.graph.legs c top,
      IsSurfaceLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x := by
  obtain ⟨r', e'⟩ := b'
  have hfig1 : D'.figure.1 = (D.figure.mapSpace G).1 := congrArg Prod.fst hfig
  have hq : (x, level top) ∈ unitSquare := Diagram.mem_unitSquare_level hx top
  have h2 : (D'.strand r' (level e'),
      (1 * outward (D'.graph.dir r')) • spaceDeriv (D'.strand r') (level e') 1,
      (1 : ℝ) • D'.framing r' (level e') + (0 : ℝ) • spaceDeriv (D'.strand r') (level e') 1,
      D'.colouring.ribbon r') ∈ D'.figure.1 :=
    ⟨r', level e', Diagram.level_mem e', 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [hfig1] at h2
  obtain ⟨_, ⟨r, s, hs, a, ha, b, -, c₀, rfl⟩, hz⟩ := h2
  have hpt : G (D.strand r s) = D'.strand r' (level e') := congrArg Prod.fst hz
  have h3 : D.strand r s = D.plaque c (x, level top) := by
    apply hinj (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
      (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
    rw [hpt, hleg'.1, hκ _ hq]
  obtain ⟨e, top', hb, rfl, htop⟩ := D.strand_plaque r c s _ hs hq h3
  have htop' : top' = top := (Diagram.level_inj htop).symm
  subst htop'
  obtain ⟨x₀, hx₀, hleg⟩ := D.exists_isSurfaceLegAt hb
  obtain rfl : x₀ = x := D.eq_of_isSurfaceLegAt hx₀ hx hleg h3
  exact ⟨(r, e), hb, hleg⟩

/-- A differentiable map of `M × ℝ` that is injective on a diagram and carries its figure onto
the figure of a second diagram, and a coupon of the first onto a coupon of the second, keeps the
list of the directions of the ribbons attached along each base of the coupon. -/
theorem map_legs_eq_of_figure_eq_mapSpace {D D' : SurfaceDiagram U A B} {G : M × ℝ → M × ℝ}
    (hG₁ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) p)
    (hG₂ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) p)
    (hinj : InjOn G D.support) (hfig : D'.figure = D.figure.mapSpace G)
    {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons}
    (hκ : ∀ q ∈ unitSquare, D'.plaque c' q = G (D.plaque c q)) (top : Bool) :
    (D.graph.legs c top).map (fun b => b.2 == D.graph.dir b.1) =
      (D'.graph.legs c' top).map (fun b => b.2 == D'.graph.dir b.1) := by
  obtain ⟨xs, hs, hxs, hall⟩ := D.legs_attached c top
  obtain ⟨xs', hs', hxs', hall'⟩ := D'.legs_attached c' top
  -- the ribbons are attached at the same points of the two bases
  have hxx : xs = xs' := by
    refine hs.eq_of_mem_iff hs' fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨b, -, hleg⟩ := exists_mem_of_forall₂_right hall hx
      obtain ⟨b', hb', hleg', -⟩ :=
        exists_leg_of_figure_eq_mapSpace hG₁ hG₂ hfig hκ (hxs x hx) hleg
      obtain ⟨y, hy, hleg''⟩ := exists_mem_of_forall₂_left hall' hb'
      obtain rfl : y = x := D'.eq_of_isSurfaceLegAt (hxs' y hy) (hxs x hx) hleg'' hleg'.1
      exact hy
    · obtain ⟨b', -, hleg'⟩ := exists_mem_of_forall₂_right hall' hx
      obtain ⟨b, hb, hleg⟩ :=
        exists_leg_of_figure_eq_mapSpace_symm hinj hfig hκ (hxs' x hx) hleg'
      obtain ⟨y, hy, hleg''⟩ := exists_mem_of_forall₂_left hall hb
      obtain rfl : y = x := D.eq_of_isSurfaceLegAt (hxs y hy) (hxs' x hx) hleg'' hleg.1
      exact hy
  subst hxx
  refine map_eq_map_of_forall₂ hall hall' fun b _ b' hb' x hx hleg hleg' => ?_
  obtain ⟨b'', hb'', hleg'', h⟩ :=
    exists_leg_of_figure_eq_mapSpace hG₁ hG₂ hfig hκ (hxs x hx) hleg
  obtain rfl : b'' = b' :=
    D'.eq_of_mem_legs_of_strand_eq hb'' hb' (hleg''.1.trans hleg'.1.symm)
  exact h

/-- A differentiable map of `M × ℝ` that is injective on a diagram and carries its figure onto
the figure of a second diagram keeps the directions of the ribbons at the coupons. -/
theorem couponDirections_eq_of_figure_eq_mapSpace {D D' : SurfaceDiagram U A B}
    {G : M × ℝ → M × ℝ}
    (hG₁ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y).1) p)
    (hG₂ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (G y).2) p)
    (hinj : InjOn G D.support) (hfig : D'.figure = D.figure.mapSpace G) :
    D.graph.couponDirections = D'.graph.couponDirections := by
  have hfig2 : D'.figure.2 = (D.figure.mapSpace G).2 := congrArg Prod.snd hfig
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    have h1 : ((fun w : (unitSquare → M × ℝ) × Arrow C => (G ∘ w.1, w.2))
        (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c))) ∈
        (D.figure.mapSpace G).2 := mem_image_of_mem _ ⟨c, rfl⟩
    rw [← hfig2] at h1
    obtain ⟨c', hc'⟩ := h1
    have hκ : ∀ q ∈ unitSquare, D'.plaque c' q = G (D.plaque c q) := fun q hq =>
      congrFun (congrArg Prod.fst hc') ⟨q, hq⟩
    exact ⟨c', Prod.ext (map_legs_eq_of_figure_eq_mapSpace hG₁ hG₂ hinj hfig hκ false).symm
      (map_legs_eq_of_figure_eq_mapSpace hG₁ hG₂ hinj hfig hκ true).symm⟩
  · rintro ⟨c', rfl⟩
    have h1 : (unitSquare.domRestrict (D'.plaque c'), Arrow.mk (D'.colouring.coupon c')) ∈
        D'.figure.2 := ⟨c', rfl⟩
    rw [hfig2] at h1
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h1
    have hκ : ∀ q ∈ unitSquare, D'.plaque c' q = G (D.plaque c q) := fun q hq =>
      (congrFun (congrArg Prod.fst hc) ⟨q, hq⟩).symm
    exact ⟨c, Prod.ext (map_legs_eq_of_figure_eq_mapSpace hG₁ hG₂ hinj hfig hκ false)
      (map_legs_eq_of_figure_eq_mapSpace hG₁ hG₂ hinj hfig hκ true)⟩

/-- Isotopic diagrams over a surface have the same directions of ribbons at their coupons. -/
theorem IsotopicB.couponDirections_eq {D D' : SurfaceDiagram U A B} (h : D.IsotopicB D') :
    D.graph.couponDirections = D'.graph.couponDirections := by
  refine FurtherNotions.SurfaceDeformation.eq_of_isotopicB (f := fun D => D.graph.couponDirections)
    (fun {H D D'} hH h1 => ?_) (fun h => couponDirections_eq_of_figure_eq_mapSpace (G := fun q => q)
      (fun _ => mdifferentiableAt_fst) (fun _ => mdifferentiableAt_snd) (injOn_id _)
      (h.symm.trans (SurfaceFigure.mapSpace_id _).symm)) (fun _ _ _ => rfl) h
  obtain ⟨hsm, -, -, hstep, -⟩ := hH
  have hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H 1) :=
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  exact couponDirections_eq_of_figure_eq_mapSpace
    (fun p => (contMDiff_fst.comp hH).mdifferentiableAt (by simp))
    (fun p => (contMDiff_snd.comp hH).mdifferentiableAt (by simp))
    (hstep 1 ⟨zero_le_one, le_rfl⟩).1 h1

/-- Isomorphic diagrams over a surface have the same directions of ribbons at their coupons: for
every coupon of the one the other has a coupon with the same number of ribbons attached along
each base, directed into the coupon or out of it in the same order. -/
theorem Isomorphic.couponDirections_eq {D D' : SurfaceDiagram U A B} (h : D.Isomorphic D') :
    D.graph.couponDirections = D'.graph.couponDirections := by
  induction h with
  | rel D D' h =>
    obtain h | ⟨_, _, _, _, _, _, h⟩ := h
    · exact h.couponDirections_eq
    · exact congrArg (fun d : FurtherNotions.RibbonGraphB.SurfaceDiagram.Data C M =>
        d.1.couponDirections) h.symm
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- Two diagrams over a surface with the same class under isomorphism are isomorphic. -/
theorem isomorphic_of_mk_eq {T T' : SurfaceDiagram U A B}
    (h : Quot.mk (Isomorphic (A := A) (B := B)) T = Quot.mk _ T') : T.Isomorphic T' :=
  (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h)

end SurfaceDiagram

end RibbonGraphB
