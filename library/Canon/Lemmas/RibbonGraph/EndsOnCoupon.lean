import Canon.Lemmas.RibbonGraph.CommonLegs
import Canon.Lemmas.RibbonGraph.LegsOnCoupon

/-!
# The points at which ribbons end on a coupon

When two diagrams placed in a space share a coupon, ribbons end there at the same points, in the
same order.

## Main results

* `RibbonGraphB.Diagram.map_ends_eq_of_isSameCoupon`.
-/

open CategoryTheory MonoidalCategory Set

universe v u v' u'

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [RightRigidCategory K]
  {A B : Boundary C} {A' B' : Boundary K} {D : Diagram A B} {D' : Diagram A' B'}
  {X : Type*} {ψ ψ' : ℝ × ℝ × ℝ → X} {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons}
  {N N' : Set (ℝ × ℝ × ℝ)}

/-- The ends of ribbons on a base of a coupon of one diagram are ends of ribbons on that of the
other one. -/
theorem mem_map_ends (hsame : IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque c))
      (ψ' ∘ unitSquare.domRestrict (D'.plaque c')))
    (hN : ∀ q ∈ unitSquare, D.plaque c q ∈ N) (hinj : InjOn ψ N)
    (hN' : ∀ q ∈ unitSquare, D'.plaque c' q ∈ N')
    (hfrom : ∀ z' ∈ D'.figure.1, z'.1 ∈ N' → (∃ q ∈ unitSquare, ψ (D.plaque c q) = ψ' z'.1) →
      ∃ z ∈ D.figure.1, z.1 ∈ N ∧ ψ z.1 = ψ' z'.1) {top : Bool} {p : X}
    (hp : p ∈ (D'.graph.legs c' top).map fun b => ψ' (D'.strand b.1 (level b.2))) :
    p ∈ (D.graph.legs c top).map fun b => ψ (D.strand b.1 (level b.2)) := by
  obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hp
  obtain ⟨y, hy, hleg, -⟩ := D'.exists_isLegAt hb'
  have hyq := mem_unitSquare_level hy top
  obtain ⟨ρ, hρ, hb, -⟩ := hsame
  have hy' : ψ' (D'.plaque c' (y, level top)) = ψ (D.plaque c (ρ ⟨_, hyq⟩)) := hρ ⟨_, hyq⟩
  have hlev : (ρ ⟨_, hyq⟩ : ℝ × ℝ).2 = level top := by
    cases top
    exacts [(hb ⟨_, hyq⟩).1.2 rfl, (hb ⟨_, hyq⟩).2.2 rfl]
  obtain ⟨z', hz', hzp⟩ := D'.exists_mem_figure_level b'
  obtain ⟨z, hz, hzN, e⟩ := hfrom z' hz' (hzp.trans hleg ▸ hN' _ hyq)
    ⟨_, (ρ ⟨_, hyq⟩).2, hy'.symm.trans (congrArg ψ' (hzp.trans hleg).symm)⟩
  have hz₁ : z.1 = D.plaque c (ρ ⟨_, hyq⟩) := hinj hzN (hN _ (ρ _).2)
    (e.trans ((congrArg ψ' (hzp.trans hleg)).trans hy'))
  obtain ⟨r, s, hs, _, -, _, -, _, hzs⟩ := hz
  obtain ⟨e', top', hb'', rfl, htop⟩ := D.strand_plaque r c s _ hs (ρ ⟨_, hyq⟩).2
    ((congrArg Prod.fst hzs).symm.trans hz₁)
  obtain rfl := level_inj (hlev.symm.trans htop)
  refine List.mem_map.2 ⟨(r, e'), hb'', ?_⟩
  exact (congrArg ψ (congrArg Prod.fst hzs).symm).trans (e.trans (congrArg ψ' hzp))

/-- **The points at which ribbons end on a coupon**: when two diagrams are placed in a space so that
they share a coupon and the points of the ribbons on it, ribbons end on it at the same points, in
the same order. -/
theorem map_ends_eq_of_isSameCoupon (hsame : IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque c))
      (ψ' ∘ unitSquare.domRestrict (D'.plaque c')))
    (hN : ∀ q ∈ unitSquare, D.plaque c q ∈ N) (hinj : InjOn ψ N)
    (hN' : ∀ q ∈ unitSquare, D'.plaque c' q ∈ N') (hinj' : InjOn ψ' N')
    (hto : ∀ z ∈ D.figure.1, z.1 ∈ N → (∃ q ∈ unitSquare, ψ' (D'.plaque c' q) = ψ z.1) →
      ∃ z' ∈ D'.figure.1, z'.1 ∈ N' ∧ ψ' z'.1 = ψ z.1)
    (hfrom : ∀ z' ∈ D'.figure.1, z'.1 ∈ N' → (∃ q ∈ unitSquare, ψ (D.plaque c q) = ψ' z'.1) →
      ∃ z ∈ D.figure.1, z.1 ∈ N ∧ ψ z.1 = ψ' z'.1) (top : Bool) :
    (D'.graph.legs c' top).map (fun b => ψ' (D'.strand b.1 (level b.2))) =
      (D.graph.legs c top).map fun b => ψ (D.strand b.1 (level b.2)) := by
  let R (p p' : X) := ∃ x ∈ Icc (0 : ℝ) 1, ∃ x' ∈ Icc (0 : ℝ) 1, x < x' ∧
    p = ψ (D.plaque c (x, level top)) ∧ p' = ψ (D.plaque c (x', level top))
  have hI : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (x, level top) ∈ unitSquare := fun hx =>
    ⟨hx, level_mem top⟩
  have key : ∀ p p', R p p' → ¬ R p' p := by
    rintro _ _ ⟨x, hx, x', hx', hlt, rfl, rfl⟩ ⟨y, hy, y', hy', hlt', f, f'⟩
    have key : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
        ψ (D.plaque c (x, level top)) = ψ (D.plaque c (y, level top)) → x = y := fun hx hy h =>
      congrArg Prod.fst (D.plaque_injective c c _ _ (hI hx) (hI hy)
        (hinj (hN _ (hI hx)) (hN _ (hI hy)) h)).2
    rw [key hx hy' f', key hx' hy f] at hlt
    exact lt_asymm hlt hlt'
  have : Std.Irrefl R := ⟨fun b h => key b b h h⟩
  have : Std.Antisymm R := ⟨fun b b' h h' => (key b b' h h').elim⟩
  refine List.Pairwise.eq_of_mem_iff (r := R) (List.pairwise_map.2
    ((D'.pairwise_legs c' top).imp fun {b b'} h => ?_)) (List.pairwise_map.2
      ((D.pairwise_legs c top).imp fun {b b'} h => ?_)) fun p =>
        ⟨mem_map_ends hsame hN hinj hN' hfrom, mem_map_ends hsame.symm hN' hinj' hN hto⟩
  · obtain ⟨ρ, hρ, hb, hm⟩ := hsame
    obtain ⟨x, hx, x', hx', hlt, e, e'⟩ := h
    have hρ' : ∀ {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1), (ρ ⟨_, mem_unitSquare_level hx top⟩ : ℝ × ℝ) =
        ((ρ ⟨_, mem_unitSquare_level hx top⟩ : ℝ × ℝ).1, level top) := fun {x} hx => by
      refine Prod.ext rfl ?_
      cases top
      exacts [(hb ⟨_, mem_unitSquare_level hx _⟩).1.2 rfl,
        (hb ⟨_, mem_unitSquare_level hx _⟩).2.2 rfl]
    have hpt : ∀ {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1), ψ' (D'.plaque c' (x, level top)) =
        ψ (D.plaque c ((ρ ⟨_, mem_unitSquare_level hx top⟩ : ℝ × ℝ).1, level top)) := fun {x} hx =>
      (hρ ⟨_, mem_unitSquare_level hx top⟩).trans (congrArg (ψ ∘ D.plaque c) (hρ' hx))
    refine ⟨_, (ρ ⟨_, mem_unitSquare_level hx top⟩).2.1, _,
      (ρ ⟨_, mem_unitSquare_level hx' top⟩).2.1, lt_of_le_of_ne (hm _ _ rfl ?_ hlt.le) fun h => ?_,
      (congrArg ψ' e).trans (hpt hx), (congrArg ψ' e').trans (hpt hx')⟩
    · cases top
      exacts [.inl rfl, .inr rfl]
    · have := ρ.injective (Subtype.ext ((hρ' hx).trans ((congrArg (·, level top) h).trans
        (hρ' hx').symm)))
      exact hlt.ne (congrArg (fun q : unitSquare => (q : ℝ × ℝ).1) this)
  · obtain ⟨x, hx, x', hx', hlt, e, e'⟩ := h
    exact ⟨x, Ioo_subset_Icc_self hx, x', Ioo_subset_Icc_self hx', hlt, congrArg ψ e,
      congrArg ψ e'⟩

end RibbonGraphB.Diagram
