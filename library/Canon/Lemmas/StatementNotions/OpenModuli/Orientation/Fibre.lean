/-
The relative cohomology of a family of spaces is that of a member.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.CocycleGlue

/-!
# The relative cohomology of a member of a family

Let `A` be an open subset of the product `B × S` that is a disjoint union of products of `B` with
simply connected spaces, embedded over the simply connected space `B`.  The cohomology of
`(B × S, A)` in degrees zero and one is that of a fibre.

## Main statements

* `StatementNotions.OpenModuli.isQuis_relRestrict_fibre`.
-/

open Set Topology DetCohomology Function

universe u

namespace StatementNotions.OpenModuli

variable {B S H : Type u} [TopologicalSpace B] [TopologicalSpace S] [TopologicalSpace H]

/-- Paths in a product with a simply connected space are homotopic if their second components
are. -/
theorem homotopic_of_snd [SimplyConnectedSpace B] {x y : B × S} {p q : Path x y}
    (h : (p.map continuous_snd).Homotopic (q.map continuous_snd)) : p.Homotopic q := by
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk p),
    ← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk q)]
  exact congrArg₂ _ (Subsingleton.elim _ _) (Path.Homotopic.Quotient.eq.2 h)

/-- A cocycle vanishes on constant paths. -/
theorem IsRelCocycle.refl {A : Set S} {c : ∀ x y : S, Path x y → ℤ} (hc : IsRelCocycle A c)
    (x : S) : c _ _ (Path.refl x) = 0 := by
  have := hc.trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at this
  omega

/-- Cocycles on simply connected spaces are coboundaries. -/
theorem IsRelCocycle.exists_primitive [SimplyConnectedSpace S] {A : Set S}
    {c : ∀ x y : S, Path x y → ℤ} (hc : IsRelCocycle A c) (x₀ : S) :
    ∃ f : S → ℤ, f x₀ = 0 ∧ ∀ {x y} (p : Path x y), c _ _ p = f y - f x := by
  refine ⟨fun x => c _ _ (PathConnectedSpace.somePath x₀ x), ?_, fun {x y} p => ?_⟩
  · exact (hc.homotopic (SimplyConnectedSpace.paths_homotopic _ _)).trans (hc.refl x₀)
  · rw [eq_sub_iff_add_eq', ← hc.trans]
    exact hc.homotopic (SimplyConnectedSpace.paths_homotopic _ _)

/-- A cocycle has a primitive on a disjoint union of simply connected open sets. -/
theorem IsRelCocycle.exists_primitive_iUnion [SimplyConnectedSpace H] {K : Type*} {a : K → C(H, S)}
    (ha : ∀ k, IsOpenEmbedding (a k)) (hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q) {A : Set S}
    {c : ∀ x y : S, Path x y → ℤ} (hc : IsRelCocycle A c) (x₀ : H) :
    ∃ g : S → ℤ, (∀ k, g (a k x₀) = 0) ∧
      ∀ {x y} (p : Path x y), (∀ t, ∃ k z, a k z = p t) → c _ _ p = g y - g x := by
  have hc' : IsRelCocycle ∅ c := ⟨hc.trans, hc.homotopic, fun p hp => (hp 0).elim⟩
  choose f hf₀ hf using fun k =>
    ((relRestrict (a k) (mapsTo_empty (a k) ∅)).φ₁ ⟨c, hc'⟩).2.exists_primitive x₀
  classical
  let g : S → ℤ := fun q => if h : ∃ k p, a k p = q then f h.choose h.choose_spec.choose else 0
  have hg : ∀ k p, g (a k p) = f k p := by
    intro k p
    have h : ∃ l r, a l r = a k p := ⟨k, p, rfl⟩
    have h₁ : h.choose = k := by
      by_contra hk
      exact hne _ _ hk _ _ h.choose_spec.choose_spec
    have h₂ : ∀ l (r : H), l = k → a l r = a k p → f l r = f k p := by
      rintro l r rfl hr
      rw [(ha l).injective hr]
    exact (dif_pos h).trans (h₂ _ _ h₁ h.choose_spec.choose_spec)
  let e : relCocycles (∅ : Set S) :=
    ⟨c, hc'⟩ - relCoboundary ∅ ⟨g, fun _ hx => absurd hx (notMem_empty _)⟩
  refine ⟨g, fun k => (hg k x₀).trans (hf₀ k), fun {x y} p hp => sub_eq_zero.1 ?_⟩
  refine e.2.eq_zero_of_iUnion (W := fun k => range (a k)) (B := {q | ∃ k z, a k z = q})
    (fun k => (ha k).isOpen_range) (fun q ⟨k, z, hz⟩ => mem_iUnion.2 ⟨k, z, hz⟩)
      (fun k x y q _ hq => ?_) p hp
  have h := hf k (liftPath (ha k) q hq)
  have hz : ∀ z : range (a k), f k ((ha k).toHomeomorph.symm z) = g z := fun z =>
    (hg k _).symm.trans (congrArg (g ∘ Subtype.val) ((ha k).toHomeomorph.apply_symm_apply z))
  rw [hz, hz] at h
  change c _ _ q - (g y - g x) = 0
  rw [← h, sub_eq_zero]
  exact VanKampen.congr_of_forall_eq c _ _ fun t => (apply_liftPath (ha k) q hq t).symm

/-- The inclusion of the fibre over `b`. -/
def fibreMap (b : B) : C(S, B × S) := ⟨fun x => (b, x), by fun_prop⟩

variable {K : Type*} {a : K → C(B × H, B × S)}

theorem isQuis_relRestrict_fibre [SimplyConnectedSpace B] [SimplyConnectedSpace H]
    (ha : ∀ k, IsOpenEmbedding (a k)) (hfst : ∀ k p, (a k p).1 = p.1)
    (hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q) (b : B) {A : Set (B × S)} {C : Set S}
    (hA : ∀ q, q ∈ A ↔ ∃ k p, a k p = q) (hC : ∀ x, x ∈ C ↔ (b, x) ∈ A)
    (hb : MapsTo (fibreMap b) C A) : (relRestrict (fibreMap b) hb).IsQuis := by
  -- the paths over a path in the base
  let σ : ∀ (b' : B) (x : S), Path (b, x) (b', x) := fun b' x =>
    (PathConnectedSpace.somePath b b').prod (Path.refl x)
  -- the points of `A` are joined to the fibre in `A`
  have key : ∀ q ∈ A, ∃ x, ∃ p : Path (b, x) q, x ∈ C ∧ ∀ t, p t ∈ A := by
    intro q hq
    obtain ⟨k, ⟨b', z⟩, rfl⟩ := (hA q).1 hq
    refine ⟨(a k (b, z)).2, (((PathConnectedSpace.somePath b b').prod (Path.refl z)).map
      (a k).continuous).cast (Prod.ext (hfst k (b, z)).symm rfl) rfl,
        (hC _).2 ((hA _).2 ⟨k, (b, z), ?_⟩),
        fun t => (hA _).2 ⟨k, _, rfl⟩⟩
    exact Prod.ext (hfst k _) rfl
  refine ⟨fun m hm hm' => ?_, fun n hn => ?_, fun c n hcn => ?_, fun c => ?_⟩
  · refine Subtype.ext (funext fun q => ?_)
    have h₁ : m.1 q - m.1 (b, q.2) = 0 :=
      congrFun (congrFun (congrFun (congrArg Subtype.val hm) _) _) (σ q.1 q.2)
    have h₂ : m.1 (b, q.2) = 0 := congrFun (congrArg Subtype.val hm') q.2
    rwa [h₂, sub_zero] at h₁
  · have hn' : ∀ {x y : S} (p : Path x y), n.1 y = n.1 x := fun {x y} p =>
      sub_eq_zero.1 (congrFun (congrFun (congrFun (congrArg Subtype.val hn) x) y) p)
    refine ⟨⟨fun q => n.1 q.2, fun q hq => ?_⟩, ?_, rfl⟩
    · obtain ⟨x, p, hx, -⟩ := key q hq
      exact (hn' (p.map continuous_snd)).trans (n.2 x hx)
    · exact Subtype.ext (funext fun x => funext fun y => funext fun p =>
        sub_eq_zero.2 (hn' (p.map continuous_snd)))
  · have hcn' : ∀ {x y : S} (p : Path x y),
        c.1 _ _ (p.map (fibreMap b).continuous) = n.1 y - n.1 x := fun {x y} p =>
      congrFun (congrFun (congrFun (congrArg Subtype.val hcn) x) y) p
    let m : B × S → ℤ := fun q => n.1 q.2 + c.1 _ _ (σ q.1 q.2)
    have hm : ∀ {q r : B × S} (p : Path q r), m r - m q = c.1 _ _ p := by
      rintro ⟨q₁, q₂⟩ ⟨r₁, r₂⟩ p
      let τ : Path (b, q₂) (b, r₂) := (p.map continuous_snd).map (fibreMap b).continuous
      have h : ((σ q₁ q₂).trans p).Homotopic (τ.trans (σ r₁ r₂)) := by
        refine homotopic_of_snd ?_
        rw [Path.map_trans, Path.map_trans]
        exact ⟨(Path.Homotopy.reflTrans (p.map continuous_snd)).trans
          (Path.Homotopy.transRefl (p.map continuous_snd)).symm⟩
      have h' := c.2.homotopic h
      have hτ : c.1 _ _ τ = n.1 r₂ - n.1 q₂ := hcn' (p.map continuous_snd)
      rw [c.2.trans, c.2.trans, hτ] at h'
      change n.1 r₂ + c.1 _ _ (σ r₁ r₂) - (n.1 q₂ + c.1 _ _ (σ q₁ q₂)) = _
      linarith
    refine ⟨⟨m, fun q hq => ?_⟩, Subtype.ext (funext fun x => funext fun y => funext fun p => hm p)⟩
    obtain ⟨x, p, hx, hp⟩ := key q hq
    have h₁ := hm p
    rw [c.2.eq_zero p hp] at h₁
    have h₂ : m (b, x) = 0 := by
      change n.1 x + c.1 _ _ (σ b x) = 0
      rw [n.2 x hx, zero_add, ← c.2.refl (b, x)]
      exact c.2.homotopic (homotopic_of_snd (Path.Homotopic.refl _))
    omega
  · have : SimplyConnectedSpace (B × H) := SimplyConnectedSpace.prod
    let c₀ := (relRestrict ⟨Prod.snd, continuous_snd⟩ (mapsTo_empty (Prod.snd : B × S → S) C)).φ₁ c
    obtain ⟨g, hg₀, hg⟩ := c₀.2.exists_primitive_iUnion ha hne (b, Classical.arbitrary H)
    let e := c₀ - relCoboundary ∅ ⟨g, fun _ hx => absurd hx (notMem_empty _)⟩
    have he : ∀ {x y : B × S} (p : Path x y), (∀ t, p t ∈ A) → e.1 _ _ p = 0 := fun p hp =>
      sub_eq_zero.2 (hg p fun t => (hA _).1 (hp t))
    refine ⟨⟨e.1, e.2.trans, e.2.homotopic, he⟩, ⟨g ∘ fibreMap b, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨k, ⟨b', z⟩, hz⟩ := (hA _).1 ((hC x).1 hx)
      obtain rfl : b' = b := (hfst k _).symm.trans (congrArg Prod.fst hz)
      let p := ((Path.refl b').prod (PathConnectedSpace.somePath (Classical.arbitrary H) z)).map
        (a k).continuous
      have h := hg p fun t => ⟨k, _, rfl⟩
      rw [hg₀, sub_zero] at h
      refine (congrArg g hz.symm).trans (h.symm.trans
        (c.2.eq_zero _ fun t => (hC _).2 ((hA _).2
          ⟨k, (b', PathConnectedSpace.somePath (Classical.arbitrary H) z t), ?_⟩)))
      exact Prod.ext (hfst k _) rfl
    · refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
      change c.1 x y p = c.1 _ _ ((p.map (fibreMap b).continuous).map continuous_snd) -
        (g (b, y) - g (b, x)) + (g (b, y) - g (b, x))
      rw [sub_add_cancel]
      rfl

end StatementNotions.OpenModuli
