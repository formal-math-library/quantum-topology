/-
The part at the rim of a surface with exact cochains.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.ExactSurface
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Connected

/-!
# The part at the rim

The interior points that are not joined to the rim carry closed components.  Without them a surface
on the rim of a knot is connected, and when its closed cochains are exact it is a disc.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.farPts`: the interior points not joined to the rim.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_isSpherical_of_forall_exact`.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

/-- An equivalence of a closed part follows from one of the whole. -/
theorem rel_of_closed_part {Φ Ψ : Type*} (e : Ψ → Φ) (he : Function.Injective e) (T : Setoid Φ)
    (S : Setoid Ψ) (gen : Φ → Φ → Prop) (hT : T = Relation.EqvGen.setoid gen)
    (h : ∀ a b, gen a b → (∃ x, e x = a ∨ e x = b) → ∃ x y, e x = a ∧ e y = b ∧ S x y)
    {x y : Ψ} (hxy : T (e x) (e y)) : S x y := by
  subst hT
  suffices key : ∀ a b, Relation.EqvGen gen a b →
      (∀ x, e x = a → ∃ y, e y = b ∧ S x y) ∧ ∀ y, e y = b → ∃ x, e x = a ∧ S x y by
    obtain ⟨y', hy', hS⟩ := (key _ _ hxy).1 x rfl
    rwa [← he hy']
  intro a b hab
  induction hab with
  | rel a b hab =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨x', y, hx', hy, hS⟩ := h a b hab ⟨x, .inl hx⟩
      exact ⟨y, hy, he (hx.trans hx'.symm) ▸ hS⟩
    · obtain ⟨x, y', hx, hy', hS⟩ := h a b hab ⟨y, .inr hy⟩
      exact ⟨x, hx, he (hy.trans hy'.symm) ▸ hS⟩
  | refl a => exact ⟨fun x hx => ⟨x, hx, S.refl' x⟩, fun y hy => ⟨y, hy, S.refl' y⟩⟩
  | symm a b _ ih =>
    exact ⟨fun x hx => let ⟨y, hy, hS⟩ := ih.2 x hx; ⟨y, hy, S.symm' hS⟩,
      fun y hy => let ⟨x, hx, hS⟩ := ih.1 y hy; ⟨x, hx, S.symm' hS⟩⟩
  | trans a b c _ _ ih ih' =>
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨y, hy, hS⟩ := ih.1 x hx
      obtain ⟨z, hz, hS'⟩ := ih'.1 y hy
      exact ⟨z, hz, S.trans' hS hS'⟩
    · obtain ⟨y, hy, hS'⟩ := ih'.2 z hz
      obtain ⟨x, hx, hS⟩ := ih.2 y hy
      exact ⟨x, hx, S.trans' hS hS'⟩

namespace Sheet

variable {n : ℕ} {R : Rim n} [NeZero n] (S : Sheet R)

/-- All flags at one interior point. -/
theorem flagSetoid_of_inl {q : Fin n × ℤ} {x y : R.Flag S.pts} (hx : x.1.2.1 = .inl q)
    (hy : y.1.2.1 = .inl q) :
    flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) x y :=
  flagSetoid_of_pointOf_eq (by
    obtain ⟨⟨k, p, b⟩, hp⟩ := x
    obtain ⟨⟨k', p', b'⟩, hp'⟩ := y
    obtain rfl : p = .inl q := hx
    obtain rfl : p' = .inl q := hy
    rfl)

/-- Flags at two vertices of a knot. -/
theorem flagSetoid_of_inr (hR : R.IsKnot) {s t : Fin n × ℤ} {x y : R.Flag S.pts}
    (hx : x.1.2.1 = .inr s) (hy : y.1.2.1 = .inr t) :
    flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) x y :=
  flagSetoid_of_vertex hR (s := s.1) (t := t.1)
    (by obtain ⟨⟨k, p, b⟩, hp⟩ := x; obtain rfl : p = .inr s := hx; rfl)
    (by obtain ⟨⟨k, p, b⟩, hp⟩ := y; obtain rfl : p = .inr t := hy; rfl)

open Classical in
/-- The interior points not joined to the rim. -/
noncomputable def farPts : Finset (Fin n × ℤ) :=
  S.pts.filter fun q => ∀ u v : R.Flag S.pts, u.1.2.1 = .inl q → v.1.2.1.isRight →
    ¬ flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) u v

/-- The points off the rim form a closed part. -/
theorem isClosedPart_farPts : S.IsClosedPart S.farPts := by
  classical
  refine ⟨Finset.filter_subset _ _, fun k q hq => ?_⟩
  obtain ⟨hq, hfar⟩ := Finset.mem_filter.1 hq
  let z : R.Flag S.pts := ⟨(k, .inl q, true), (R.inl_mem_levelPts S.pts k).2 hq, R.meets_inl q _⟩
  have hz := flagSetoid_apply₀ S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) z
  rcases hm : S.mate k (.inl q) with r | r
  · have hr : r ∈ S.pts := (R.inl_mem_levelPts S.pts k).1
      (hm ▸ S.mate_mem k _ ((R.inl_mem_levelPts S.pts k).2 hq))
    exact ⟨r, Finset.mem_filter.2 ⟨hr, fun u v hu hv e => hfar z v rfl hv
      (Setoid.trans' _ (Setoid.trans' _ hz
        (flagSetoid_of_inl S (x := S.changeEnd z) hm hu)) e)⟩, rfl⟩
  · refine absurd hz (hfar z (S.changeEnd z) rfl ?_)
    rw [changeEnd_val]
    exact congrArg Sum.isRight hm

/-- The part at the rim as a surface. -/
noncomputable abbrev mainPart : Sheet R := S.erase S.farPts S.isClosedPart_farPts

/-- A flag of the part at the rim as one of the surface. -/
def ofMainPart (x : R.Flag S.mainPart.pts) : R.Flag S.pts :=
  ⟨x.1, (mem_levelPts_sdiff.1 x.2.1).1, x.2.2⟩

/-- No two flags of the part become one. -/
theorem ofMainPart_injective : Function.Injective S.ofMainPart := fun _ _ h =>
  Subtype.ext (congrArg (fun u : R.Flag S.pts => u.1) h)

/-- The changes of the part are those of the surface. -/
theorem ofMainPart_change (x : R.Flag S.mainPart.pts) :
    S.ofMainPart (S.mainPart.changeEnd x) = S.changeEnd (S.ofMainPart x) ∧
      S.ofMainPart (R.changeSide S.mainPart.pts x) = R.changeSide S.pts (S.ofMainPart x) ∧
      S.ofMainPart (R.changePolygon S.mainPart.pts x) = R.changePolygon S.pts (S.ofMainPart x) :=
  ⟨Subtype.ext rfl, Subtype.ext rfl, Subtype.ext (by simp [ofMainPart, Rim.changePolygon_val])⟩

/-- The part holds whole classes: a flag joined to one of it is one of it. -/
theorem exists_ofMainPart {u : R.Flag S.pts} {x : R.Flag S.mainPart.pts}
    (h : flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) (S.ofMainPart x) u) :
    ∃ y, S.ofMainPart y = u := by
  classical
  refine ⟨⟨u.1, mem_levelPts_sdiff.2 ⟨u.2.1, fun q hq e => ?_⟩, u.2.2⟩, rfl⟩
  obtain ⟨hqp, hfar⟩ := Finset.mem_filter.1 hq
  rcases hp : (S.ofMainPart x).1.2.1 with r | r
  · have hr : r ∉ S.farPts := fun hr => (mem_levelPts_sdiff.1 x.2.1).2 r hr hp
    simp only [farPts, Finset.mem_filter, not_and, not_forall, not_not] at hr
    obtain ⟨a, b, ha, hb, hab⟩ := hr (by simpa [hp] using (S.ofMainPart x).2.1)
    exact hfar u b e hb (Setoid.trans' _ (Setoid.symm' _ h)
      (Setoid.trans' _ (flagSetoid_of_inl S hp ha) hab))
  · exact hfar u _ e (by rw [hp]; rfl) (Setoid.symm' _ h)

/-- **The part at the rim of a knot is connected.** -/
theorem isConnected_mainPart (hR : R.IsKnot) : S.mainPart.IsConnected := by
  classical
  intro x y
  refine rel_of_closed_part S.ofMainPart S.ofMainPart_injective
    (flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)) _
    (fun a b => b = S.changeEnd a ∨ b = R.changeSide S.pts a ∨ b = R.changePolygon S.pts a)
    (le_antisymm ?_ ?_) ?_ ?_
  · exact flagSetoid_le (fun a => .rel _ _ (.inl rfl)) (fun a => .rel _ _ (.inr (.inl rfl)))
      fun a => .rel _ _ (.inr (.inr rfl))
  · refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl | rfl)
    exacts [flagSetoid_apply₀ _ _ _ _, flagSetoid_apply₁ _ _ _ _, flagSetoid_apply₂ _ _ _ _]
  · intro a b hab hx
    obtain ⟨u, rfl⟩ : ∃ u, S.ofMainPart u = a := by
      obtain ⟨x, hx | hx⟩ := hx
      · exact ⟨x, hx⟩
      · refine S.exists_ofMainPart (x := x) (hx ▸ Setoid.symm' _ ?_)
        rcases hab with rfl | rfl | rfl
        exacts [flagSetoid_apply₀ _ _ _ _, flagSetoid_apply₁ _ _ _ _, flagSetoid_apply₂ _ _ _ _]
    obtain ⟨c₀, c₁, c₂⟩ := S.ofMainPart_change u
    rcases hab with rfl | rfl | rfl
    exacts [⟨u, _, rfl, c₀, flagSetoid_apply₀ _ _ _ _⟩, ⟨u, _, rfl, c₁, flagSetoid_apply₁ _ _ _ _⟩,
      ⟨u, _, rfl, c₂, flagSetoid_apply₂ _ _ _ _⟩]
  · have key : ∀ z, ∃ v : R.Flag S.pts, v.1.2.1.isRight ∧
        flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) (S.ofMainPart z) v := by
      intro z
      rcases hz : (S.ofMainPart z).1.2.1 with r | r
      · have hr : r ∉ S.farPts := fun hr => (mem_levelPts_sdiff.1 z.2.1).2 r hr hz
        simp only [farPts, Finset.mem_filter, not_and, not_forall, not_not] at hr
        obtain ⟨a, b, ha, hb, hab⟩ := hr (by simpa [hz] using (S.ofMainPart z).2.1)
        exact ⟨b, hb, Setoid.trans' _ (flagSetoid_of_inl S hz ha) hab⟩
      · exact ⟨_, by rw [hz]; rfl, Setoid.refl' _ _⟩
    obtain ⟨v, hv, hxv⟩ := key x
    obtain ⟨w, hw, hyw⟩ := key y
    obtain ⟨s, hs⟩ := Sum.isRight_iff.1 hv
    obtain ⟨t, ht⟩ := Sum.isRight_iff.1 hw
    exact Setoid.trans' _ hxv (Setoid.trans' _ (flagSetoid_of_inr S hR hs ht) (Setoid.symm' _ hyw))

/-- **Exact cochains make the part at the rim a disc**: on the rim of a knot a surface whose closed
cochains are exact gives a connected surface of discs and spheres that is no heavier. -/
theorem exists_isSpherical_of_forall_exact [Fintype (R.Flag S.pts)]
    [DecidableRel (circleSetoid S.changeEnd (R.changeSide S.pts)).r]
    (sel : R.Flag S.pts → Prop) [DecidablePred sel]
    (hexact : ∀ c : R.Flag S.pts → ZMod 2, (∀ x, c (S.changeEnd x) = c x) →
      (∀ x, c (R.changePolygon S.pts x) = c x) →
      (∀ x, ∑ y with circleSetoid S.changeEnd (R.changeSide S.pts) x y ∧ sel y, c y = 0) →
      ∃ G : R.Flag S.pts → ZMod 2, (∀ x, G (R.changeSide S.pts x) = G x) ∧
        (∀ x, G (R.changePolygon S.pts x) = G x) ∧ ∀ x, c x = G x + G (S.changeEnd x))
    (hR : R.IsKnot) : ∃ S' : Sheet R, S'.IsSpherical ∧ S'.IsConnected ∧ S'.weight ≤ S.weight := by
  classical
  have hc := S.isConnected_mainPart hR
  refine ⟨S.mainPart, S.mainPart.isSpherical_of_eulerChar hc ?_, hc,
    Finset.card_le_card Finset.sdiff_subset⟩
  obtain ⟨base, -, hbase⟩ := S.mainPart.exists_boundary_flag ⟨0, NeZero.pos n⟩
  have : Fintype (R.Flag S.mainPart.pts) := Fintype.ofFinite _
  refine eulerChar_eq_one_of_forall_exact S.mainPart.isBorderedSurface hc hbase
    (fun x => sel (S.ofMainPart x)) fun c h₀ h₂ hcl => ?_
  let c' : R.Flag S.pts → ZMod 2 := Function.extend S.ofMainPart c 0
  have hval : ∀ x, c' (S.ofMainPart x) = c x := S.ofMainPart_injective.extend_apply c 0
  have hzero : ∀ u, (∀ x, S.ofMainPart x ≠ u) → c' u = 0 := fun u h =>
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => h x hx
  have hinv : ∀ (f : Perm (R.Flag S.pts)) (g : Perm (R.Flag S.mainPart.pts)),
      (∀ x, S.ofMainPart (g x) = f (S.ofMainPart x)) → (∀ x, c (g x) = c x) →
      ∀ u, c' (f u) = c' u := by
    intro f g hfg hg u
    by_cases hu : ∃ x, S.ofMainPart x = u
    · obtain ⟨x, rfl⟩ := hu
      rw [← hfg, hval, hval, hg]
    · push Not at hu
      rw [hzero u hu, hzero]
      exact fun x hx => hu (g.symm x) (f.injective (by rw [← hfg, Equiv.apply_symm_apply, hx]))
  obtain ⟨G, g₁, g₂, hG⟩ := hexact c'
    (hinv S.changeEnd S.mainPart.changeEnd (fun x => (S.ofMainPart_change x).1) h₀)
    (hinv (R.changePolygon S.pts) (R.changePolygon S.mainPart.pts)
      (fun x => (S.ofMainPart_change x).2.2) h₂) fun u => by
    by_cases hu : ∃ x, S.ofMainPart x = u
    · obtain ⟨x, rfl⟩ := hu
      rw [← hcl x]
      symm
      refine Finset.sum_bij (fun y _ => S.ofMainPart y) (fun y hy => ?_)
        (fun _ _ _ _ e => S.ofMainPart_injective e) (fun v hv => ?_) fun y _ => (hval y).symm
      · obtain ⟨-, hy, hs⟩ := Finset.mem_filter.1 hy
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hs⟩
        exact circleSetoid_le (r := (circleSetoid _ _).comap S.ofMainPart)
          (fun z => show circleSetoid _ _ (S.ofMainPart z) _ from
            (S.ofMainPart_change z).1 ▸ circleSetoid_left _ _ _)
          (fun z => show circleSetoid _ _ (S.ofMainPart z) _ from
            (S.ofMainPart_change z).2.1 ▸ circleSetoid_right _ _ _) hy
      · obtain ⟨-, hv, hs⟩ := Finset.mem_filter.1 hv
        obtain ⟨y, rfl⟩ := S.exists_ofMainPart (flagSetoid_le_circle hv)
        refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hs⟩, rfl⟩
        refine rel_of_closed_part S.ofMainPart S.ofMainPart_injective _ _ _ rfl ?_ hv
        intro a b hab hx
        obtain ⟨z, rfl⟩ : ∃ z, S.ofMainPart z = a := by
          obtain ⟨x', hx | hx⟩ := hx
          · exact ⟨x', hx⟩
          · refine S.exists_ofMainPart (x := x') (hx ▸ Setoid.symm' _ ?_)
            rcases hab with rfl | rfl
            exacts [flagSetoid_apply₀ _ _ _ _, flagSetoid_apply₁ _ _ _ _]
        obtain ⟨c₀, c₁, -⟩ := S.ofMainPart_change z
        rcases hab with rfl | rfl
        exacts [⟨z, _, rfl, c₀, circleSetoid_left _ _ _⟩, ⟨z, _, rfl, c₁, circleSetoid_right _ _ _⟩]
    · refine Finset.sum_eq_zero fun v hv => hzero v fun y hy => hu ?_
      exact S.exists_ofMainPart (x := y)
        (Setoid.symm' _ (hy ▸ flagSetoid_le_circle (Finset.mem_filter.1 hv).2.1))
  refine ⟨G ∘ S.ofMainPart, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [Function.comp_apply, (S.ofMainPart_change x).2.1, g₁]
  · simp only [Function.comp_apply, (S.ofMainPart_change x).2.2, g₂]
  · simp only [Function.comp_apply, (S.ofMainPart_change x).1, ← hG, hval]
where
  flagSetoid_le_circle {u v : R.Flag S.pts}
      (h : circleSetoid S.changeEnd (R.changeSide S.pts) u v) :
      flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) u v :=
    (le_sup_left : circleSetoid S.changeEnd (R.changeSide S.pts) ≤ _) h

end Sheet

end LowDimensionalTopology.Matching
